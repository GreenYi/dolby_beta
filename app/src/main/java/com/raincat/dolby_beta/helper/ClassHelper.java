package com.raincat.dolby_beta.helper;

import android.content.Context;
import android.content.Intent;
import android.content.SharedPreferences;
import android.net.Uri;


import com.annimon.stream.Stream;

import com.raincat.dolby_beta.utils.Tools;
import org.jf.dexlib2.DexFileFactory;
import org.jf.dexlib2.dexbacked.DexBackedClassDef;
import org.jf.dexlib2.dexbacked.DexBackedDexFile;
import org.jf.dexlib2.iface.MethodImplementation;
import org.jf.dexlib2.iface.MultiDexContainer;
import org.jf.dexlib2.iface.instruction.Instruction;
import org.jf.dexlib2.iface.instruction.ReferenceInstruction;
import org.jf.dexlib2.iface.reference.Reference;
import org.jf.dexlib2.iface.reference.StringReference;
import org.json.JSONObject;

import java.io.Closeable;
import java.io.File;
import java.io.Serializable;
import java.lang.reflect.Field;
import java.lang.reflect.Method;
import java.lang.reflect.Modifier;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.Comparator;
import java.util.Enumeration;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.NoSuchElementException;
import java.util.Objects;
import java.util.concurrent.ConcurrentHashMap;
import java.util.regex.Pattern;
import java.util.zip.ZipEntry;
import java.util.zip.ZipFile;

import de.robv.android.xposed.XposedBridge;
import de.robv.android.xposed.XposedHelpers;

import static de.robv.android.xposed.XposedHelpers.findClass;
import static de.robv.android.xposed.XposedHelpers.findClassIfExists;
import static de.robv.android.xposed.XposedHelpers.findMethodsByExactParameters;

/**
 * <pre>
 *     author : RainCat
 *     e-mail : nining377@gmail.com
 *     time   : 2021/04/14
 *     desc   : 类加载帮助
 *     version: 1.0
 * </pre>
 */

public class ClassHelper {
    //类加载器
    private static ClassLoader classLoader = null;
    //dex缓存
    private static List<String> classCacheList = null;
    //关键混淆类映射缓存
    private static Map<String, String> resolvedClassMap = null;
    private static final String RESOLVED_CACHE_PREFIX = "class-resolved-";
    private static final String KEY_SCAN_VERSION = "scan_version";
    private static final String SCAN_VERSION_VALUE = "2";
    private static final String KEY_AEGIS_CLASS = "aegis_class";
    private static final String KEY_AEGIS_METHOD = "aegis_method";
    private static final String KEY_ENCRYPT_INTERCEPTOR = "encrypt_interceptor";
    private static final String KEY_ENCRYPT_INTERCEPTOR_SUB = "encrypt_interceptor_sub";
    private static final String KEY_RESPONSE_CONVERTER_CLASS = "response_converter_class";
    private static final String KEY_RESPONSE_CONVERTER_METHOD = "response_converter_method";
    private static final String KEY_HTTP_REQUEST_CLASS = "http_request_class";
    private static final String KEY_HTTP_INTERCEPTOR = "http_interceptor";
    //dex缓存路径
    private static String classCachePath = null;
    //网易云版本
    private static int versionCode = 0;

    public static synchronized void getCacheClassList(final Context context, final int version, final OnCacheClassListener listener) {
        if (classLoader == null) {
            classLoader = context.getClassLoader();
            versionCode = version;
            File cacheFile = Objects.requireNonNull(context.getExternalFilesDir(null));
            if (cacheFile.exists() || cacheFile.mkdirs())
                classCachePath = cacheFile.getPath();
        }
        if (classCacheList == null || resolvedClassMap == null) {
            if (SettingHelper.getInstance().isEnable(SettingHelper.dex_key)) {
                classCacheList = FileHelper.readFileFromSD(classCachePath + File.separator + "class-" + version);
                loadResolvedClassMap(version);
            } else {
                classCacheList = new ArrayList<>();
                resolvedClassMap = new ConcurrentHashMap<>();
            }
            if (classCacheList.size() == 0 || !SCAN_VERSION_VALUE.equals(resolvedClassMap.get(KEY_SCAN_VERSION))) {
                classCacheList = new ArrayList<>();
                resolvedClassMap = new ConcurrentHashMap<>();
                new Thread(() -> getCacheClassByZip(context, version, listener)).start();
            } else
                listener.onGet();
        } else
            listener.onGet();
    }

    private static void loadResolvedClassMap(int version) {
        resolvedClassMap = new ConcurrentHashMap<>();
        List<String> lines = FileHelper.readFileFromSD(classCachePath + File.separator + RESOLVED_CACHE_PREFIX + version);
        for (String line : lines) {
            int idx = line.indexOf('=');
            if (idx > 0) {
                resolvedClassMap.put(line.substring(0, idx), line.substring(idx + 1));
            }
        }
    }

    private static void saveResolvedClassMap(int version) {
        if (resolvedClassMap == null)
            return;
        resolvedClassMap.put(KEY_SCAN_VERSION, SCAN_VERSION_VALUE);
        List<String> lines = new ArrayList<>();
        for (Map.Entry<String, String> entry : resolvedClassMap.entrySet()) {
            if (entry.getValue() != null && !entry.getValue().isEmpty()) {
                lines.add(entry.getKey() + "=" + entry.getValue());
            }
        }
        FileHelper.writeFileFromSD(classCachePath + File.separator + RESOLVED_CACHE_PREFIX + version, lines);
    }

    private static String descriptorToClassName(String descriptor) {
        if (descriptor != null && descriptor.startsWith("L") && descriptor.endsWith(";")) {
            return descriptor.substring(1, descriptor.length() - 1).replace("/", ".");
        }
        return descriptor;
    }

    private static boolean isCandidateAppClass(String type) {
        return !type.startsWith("Ljava/") && !type.startsWith("Ljavax/")
                && !type.startsWith("Landroid/") && !type.startsWith("Landroidx/")
                && !type.startsWith("Lkotlin/") && !type.startsWith("Lkotlinx/")
                && !type.startsWith("Lcom/google/") && !type.startsWith("Lokhttp3/")
                && !type.startsWith("Lokio/") && !type.startsWith("Lorg/")
                && !type.startsWith("Lcom/alibaba/") && !type.startsWith("Lio/");
    }

    private static boolean methodContainsString(org.jf.dexlib2.iface.Method method, String needle, boolean exact) {
        MethodImplementation impl = method.getImplementation();
        if (impl == null)
            return false;
        for (Instruction insn : impl.getInstructions()) {
            if (insn instanceof ReferenceInstruction) {
                Reference ref = ((ReferenceInstruction) insn).getReference();
                if (ref instanceof StringReference) {
                    String value = ((StringReference) ref).getString();
                    if (exact ? needle.equals(value) : value.contains(needle)) {
                        return true;
                    }
                }
            }
        }
        return false;
    }

    private static synchronized void getCacheClassByZip(Context context, int version, OnCacheClassListener listener) {
        try (ZipFile zipFile = new ZipFile(new File(context.getPackageResourcePath()))) {
            // 不用 ZipDexContainer 因为会验证zip里面的文件是不是dex，会慢一点
            File appInstallFile = new File(context.getPackageResourcePath());
            Enumeration<? extends ZipEntry> zip = zipFile.entries();
            String encryptBaseDescriptor = null;
            DexBackedDexFile encryptBaseDexFile = null;
            while (zip.hasMoreElements()) {
                ZipEntry dexInZip = zip.nextElement();
                if (dexInZip.getName().startsWith("classes") && dexInZip.getName().endsWith(".dex")) {
                    MultiDexContainer.DexEntry<? extends DexBackedDexFile> dexEntry = DexFileFactory.loadDexEntry(appInstallFile, dexInZip.getName(), true, null);
                    DexBackedDexFile dexFile = dexEntry.getDexFile();

                    boolean hasAegis = false;
                    boolean hasEncryptEApi = false;
                    boolean hasEmptyBody = false;
                    boolean hasCdn = false;
                    for (String s : dexFile.getStringSection()) {
                        if ("network#aegisEncryptEnabled".equals(s)) {
                            hasAegis = true;
                        } else if ("Empty response body".equals(s)) {
                            hasEmptyBody = true;
                        } else if ("CloudMusicCdnInterceptor".equals(s)) {
                            hasCdn = true;
                        } else if (s.contains("function: encryptEApi")) {
                            hasEncryptEApi = true;
                        }
                        if (hasAegis && hasEncryptEApi && hasEmptyBody && hasCdn)
                            break;
                    }

                    for (DexBackedClassDef classDef : dexFile.getClasses()) {
                        String classType = classDef.getType();
                        if (classType.contains("com/netease/cloudmusic") || classType.contains("okhttp3")) {
                            classCacheList.add(descriptorToClassName(classType));
                        }

                        if (!isCandidateAppClass(classType))
                            continue;

                        if (hasAegis && !resolvedClassMap.containsKey(KEY_AEGIS_CLASS)) {
                            for (org.jf.dexlib2.iface.Method m : classDef.getMethods()) {
                                if (m.getParameters().isEmpty() && "Z".equals(m.getReturnType())
                                        && methodContainsString(m, "network#aegisEncryptEnabled", true)) {
                                    resolvedClassMap.put(KEY_AEGIS_CLASS, descriptorToClassName(classType));
                                    resolvedClassMap.put(KEY_AEGIS_METHOD, m.getName());
                                    break;
                                }
                            }
                        }

                        if (hasEncryptEApi && encryptBaseDescriptor == null
                                && classDef.getInterfaces().contains("Lokhttp3/Interceptor;")) {
                            for (org.jf.dexlib2.iface.Method m : classDef.getMethods()) {
                                if (methodContainsString(m, "function: encryptEApi", false)) {
                                    encryptBaseDescriptor = classType;
                                    encryptBaseDexFile = dexFile;
                                    resolvedClassMap.put(KEY_ENCRYPT_INTERCEPTOR, descriptorToClassName(classType));
                                    break;
                                }
                            }
                        }

                        if (hasEmptyBody && !resolvedClassMap.containsKey(KEY_RESPONSE_CONVERTER_CLASS)
                                && "Ljava/lang/Object;".equals(classDef.getSuperclass())
                                && classDef.getInterfaces().size() == 1) {
                            for (org.jf.dexlib2.iface.Method m : classDef.getMethods()) {
                                if (!Modifier.isStatic(m.getAccessFlags())
                                        && "Ljava/lang/String;".equals(m.getReturnType())
                                        && m.getParameters().size() == 2
                                        && "Lokhttp3/Response;".equals(m.getParameters().get(1).getType())
                                        && methodContainsString(m, "Empty response body", true)) {
                                    resolvedClassMap.put(KEY_RESPONSE_CONVERTER_CLASS, descriptorToClassName(classType));
                                    resolvedClassMap.put(KEY_RESPONSE_CONVERTER_METHOD, m.getName());
                                    resolvedClassMap.put(KEY_HTTP_REQUEST_CLASS, descriptorToClassName(m.getParameters().get(0).getType()));
                                    break;
                                }
                            }
                        }

                        if (hasCdn && !resolvedClassMap.containsKey(KEY_HTTP_INTERCEPTOR)
                                && classType.startsWith("Lcom/netease/cloudmusic/network/")
                                && classDef.getInterfaces().contains("Lokhttp3/Interceptor;")) {
                            for (org.jf.dexlib2.iface.Method m : classDef.getMethods()) {
                                if (methodContainsString(m, "CloudMusicCdnInterceptor", true)) {
                                    resolvedClassMap.put(KEY_HTTP_INTERCEPTOR, descriptorToClassName(classType));
                                    break;
                                }
                            }
                        }
                    }
                }
            }
            if (encryptBaseDescriptor != null && encryptBaseDexFile != null) {
                StringBuilder subs = new StringBuilder();
                for (DexBackedClassDef classDef : encryptBaseDexFile.getClasses()) {
                    if (encryptBaseDescriptor.equals(classDef.getSuperclass())) {
                        if (subs.length() > 0)
                            subs.append(",");
                        subs.append(descriptorToClassName(classDef.getType()));
                    }
                }
                if (subs.length() > 0) {
                    resolvedClassMap.put(KEY_ENCRYPT_INTERCEPTOR_SUB, subs.toString());
                }
            }
        } catch (Exception e) {
            XposedBridge.log(e);
        } finally {
            FileHelper.writeFileFromSD(classCachePath + File.separator + "class-" + version, classCacheList);
            saveResolvedClassMap(version);
            listener.onGet();
        }
    }

    public interface OnCacheClassListener {
        void onGet();
    }

    public static List<String> getFilteredClasses(Pattern pattern, Comparator<String> comparator) {
        List<String> list = Stream.of(classCacheList)
                .filter(s -> pattern.matcher(s).find())
                .toList();
        Collections.sort(list, comparator);
        return list;
    }

    private static Class<?> getClassByXposed(String className) {
        Class<?> clazz = findClassIfExists(className, classLoader);
        if (clazz == null)
            clazz = findClassIfExists("com.netease.cloudmusic.NeteaseMusicApplication", classLoader);
        return clazz;
    }

    public static class Cookie {
        private static Class<?> clazz, abstractClazz;

        public static String getCookie(Context context) {
            if (clazz == null) {
                Pattern pattern;
                if (versionCode < 154)
                    pattern = Pattern.compile("^com\\.netease\\.cloudmusic\\.[a-z]\\.[a-z]\\.[a-z]\\.[a-z]$");
                else if (versionCode < 8008050)
                    pattern = Pattern.compile("^com\\.netease\\.cloudmusic\\.network\\.[a-z]\\.[a-z]\\.[a-z]$");
                else
                    pattern = Pattern.compile("^com\\.netease\\.cloudmusic\\.network\\.cookie\\.store\\.[a-zA-Z0-9]{1,25}$");


                List<String> list = getFilteredClasses(pattern, null);

                try {
                    abstractClazz = Stream.of(list)
                            .map(ClassHelper::getClassByXposed)
                            .filter(c -> Modifier.isPublic(c.getModifiers()))
                            .filter(c -> c.getSuperclass() == Object.class)
                            .filter(c -> Stream.of(c.getDeclaredFields()).anyMatch(m -> m.getType() == ConcurrentHashMap.class))
                            .filter(c -> Stream.of(c.getDeclaredFields()).anyMatch(m -> m.getType() == SharedPreferences.class))
                            .filter(c -> Stream.of(c.getDeclaredFields()).anyMatch(m -> m.getType() == long.class))
                            .findFirst()
                            .get();

                  if (versionCode >= 154) {
                        clazz = Stream.of(list)
                                .map(ClassHelper::getClassByXposed)
                                .filter(c -> Modifier.isPublic(c.getModifiers()))
                                .filter(m -> !Modifier.isInterface(m.getModifiers()))
                                .filter(c -> c.getSuperclass() == abstractClazz)
                                .findFirst()
                                .get();
                    } else {
                        clazz = abstractClazz;
                    }
                } catch (NoSuchElementException e) {
                    MessageHelper.sendNotification(context, MessageHelper.cookieClassNotFoundCode);
                }
            }

            Object cookieString = null;
          if (versionCode >= 154) {
                //获取静态cookie方法
                Method cookieMethod = XposedHelpers.findMethodsByExactParameters(clazz, clazz)[0];
                Object cookie = XposedHelpers.callStaticMethod(clazz, cookieMethod.getName());
              for (Method method : XposedHelpers.findMethodsByExactParameters(abstractClazz, String.class)) {
                    if (method.getTypeParameters().length == 0 && method.getModifiers() == Modifier.PUBLIC) {
                        cookieString = XposedHelpers.callMethod(cookie, method.getName());
                    }
                }
            } else {
                Method cookieMethod = XposedHelpers.findMethodsByExactParameters(clazz, String.class)[0];
                cookieString = XposedHelpers.callStaticMethod(clazz, cookieMethod.getName());
            }

            return "MUSIC_U=" + cookieString;
        }
    }

    public static class DownloadTransfer {
        private static Method checkMd5Method;
        private static Method checkDownloadStatusMethod;

        //下载完后的MD5检查
        public static Method getCheckMd5Method(Context context) {
            if (checkMd5Method == null) {
                Pattern pattern = Pattern.compile("^com\\.netease\\.cloudmusic\\.module\\.transfer\\.download\\.[a-z0-9]{1,2}$");
                List<String> list = ClassHelper.getFilteredClasses(pattern, Collections.reverseOrder());

                try {
                    checkMd5Method = Stream.of(list)
                            .map(c -> getClassByXposed(c).getDeclaredMethods())
                            .flatMap(Stream::of)
                            .filter(m -> m.getParameterTypes().length == 4)
                            .filter(m -> m.getParameterTypes()[0] == File.class)
                            .filter(m -> m.getParameterTypes()[1] == File.class)
                            .findFirst()
                            .get();
                } catch (NoSuchElementException e) {
                    MessageHelper.sendNotification(context, MessageHelper.transferClassNotFoundCode);
                }
            }
            return checkMd5Method;
        }

        //下载之前下载状态检查
        public static Method getCheckDownloadStatusMethod(Context context) {
            if (checkDownloadStatusMethod == null) {
                Pattern pattern = Pattern.compile("^com\\.netease\\.cloudmusic\\.module\\.transfer\\.download\\.[a-z0-9]{1,2}$");
                List<String> list = ClassHelper.getFilteredClasses(pattern, Collections.reverseOrder());

                try {
                    checkDownloadStatusMethod = Stream.of(list)
                            .map(c -> getClassByXposed(c).getDeclaredMethods())
                            .flatMap(Stream::of)
                            .filter(m -> m.getReturnType() == long.class)
                            .filter(m -> m.getParameterTypes().length == 5)
                            .filter(m -> m.getParameterTypes()[1] == int.class)
                            .filter(m -> m.getParameterTypes()[3] == File.class)
                            .filter(m -> m.getParameterTypes()[4] == long.class)
                            .findFirst()
                            .get();
                } catch (NoSuchElementException e) {
                    MessageHelper.sendNotification(context, MessageHelper.transferClassNotFoundCode);
                }
            }
            return checkDownloadStatusMethod;
        }
    }

    public static class MainActivitySuperClass {
        private static Class<?> clazz;
        private static List<Method> methods;
        private static Method method;

        static void getClazz(Context context) {
            if (clazz == null) {
                Class<?> mainActivityClass = findClass("com.netease.cloudmusic.activity.MainActivity", context.getClassLoader());
                clazz = mainActivityClass.getSuperclass();
            }
        }

        public static List<Method> getTabItemStringMethods(Context context) {
            if (clazz == null)
                getClazz(context);
            if (methods == null && clazz != null) {
                List<Method> methodList = Arrays.asList(clazz.getDeclaredMethods());
                methods = Stream.of(methodList)
                        .filter(m -> m.getParameterTypes().length >= 1)
                        .filter(m -> m.getReturnType() == void.class)
                        .filter(m -> m.getParameterTypes()[0] == String[].class)
                        .filter(m -> Modifier.isPublic(m.getModifiers()))
                        .toList();
            }
            return methods;
        }

        public static Method getViewPagerInitMethod(Context context) {
            if (method == null) {
                try {
                    List<Method> methodList = Arrays.asList(findClass("com.netease.cloudmusic.activity.MainActivity", context.getClassLoader()).getDeclaredMethods());
                    method = Stream.of(methodList)
                            .filter(m -> m.getParameterTypes().length == 1)
                            .filter(m -> m.getReturnType() == void.class)
                            .filter(m -> m.getParameterTypes()[0] == Intent.class)
                            .filter(m -> Modifier.isPrivate(m.getModifiers()))
                            .findFirst()
                            .get();
                } catch (Exception e) {
                    MessageHelper.sendNotification(context, MessageHelper.tabClassNotFoundCode);
                }
            }
            return method;
        }
    }

    public static class BottomTabView {
        private static Class<?> clazz;
        private static Method initMethod, refreshMethod;

        public static Class<?> getClazz(Context context) {
            if (clazz == null) {
                try {
                    Pattern pattern = Pattern.compile("^com\\.netease\\.cloudmusic\\.module\\.[a-z0-9]{1,2}\\.[a-z]$");
                    Pattern pattern2 = Pattern.compile("^com\\.netease\\.cloudmusic\\.[a-z0-9]{1,2}\\.[a-z]\\.[a-z]$");
                    Pattern pattern3 = Pattern.compile("^com\\.netease\\.cloudmusic\\.module\\.main\\.[a-z]$");
                    List<String> list = ClassHelper.getFilteredClasses(pattern, Collections.reverseOrder());
                    list.addAll(ClassHelper.getFilteredClasses(pattern2, Collections.reverseOrder()));
                    list.addAll(ClassHelper.getFilteredClasses(pattern3, Collections.reverseOrder()));
                    clazz = Stream.of(list)
                            .map(ClassHelper::getClassByXposed)
                            .filter(c -> Modifier.isPublic(c.getModifiers()))
                            .filter(m -> Modifier.isFinal(m.getModifiers()))
                            .filter(m -> !Modifier.isInterface(m.getModifiers()))
                            .filter(m -> !Modifier.isStatic(m.getModifiers()))
                            .filter(m -> !Modifier.isAbstract(m.getModifiers()))
                            .filter(c -> Stream.of(c.getDeclaredFields()).anyMatch(m -> m.getType() == String.class))
                            .filter(c -> Stream.of(c.getDeclaredFields()).anyMatch(m -> m.getType() == ArrayList.class))
                            .filter(c -> Stream.of(c.getDeclaredFields()).anyMatch(m -> m.getType() == boolean.class))
                            .filter(c -> Stream.of(c.getDeclaredMethods()).anyMatch(m -> m.getReturnType() == ArrayList.class && Modifier.isFinal(m.getModifiers()) && m.getParameterTypes().length == 0))
                            .filter(c -> Stream.of(c.getDeclaredMethods()).anyMatch(m -> m.getReturnType() == String[].class && Modifier.isFinal(m.getModifiers()) && m.getParameterTypes().length == 0))
                            .findFirst()
                            .get();
                } catch (NoSuchElementException e) {
                    MessageHelper.sendNotification(context, MessageHelper.tabClassNotFoundCode);
                }
            }
            return clazz;
        }

        public static Method getTabInitMethod(Context context) {
            if (initMethod == null) {
                Method[] methods = findMethodsByExactParameters(clazz, ArrayList.class);
                if (methods.length != 0)
                    initMethod = methods[0];
                else
                    MessageHelper.sendNotification(context, MessageHelper.tabClassNotFoundCode);
            }
            return initMethod;
        }

        public static Method getTabRefreshMethod(Context context) {
            if (refreshMethod == null) {
                Method[] methods = findMethodsByExactParameters(clazz, void.class, List.class);
                if (methods.length != 0)
                    refreshMethod = methods[0];
                else
                    MessageHelper.sendNotification(context, MessageHelper.tabClassNotFoundCode);
            }
            return refreshMethod;
        }
    }

    public static class SidebarItem {
        private static Class<?> clazz;

        public static Class<?> getClazz(Context context) {
            if (clazz == null) {
                try {
                    Pattern pattern = Pattern.compile("^com\\.netease\\.cloudmusic\\.module\\.account\\.[a-z]$");
                    Pattern pattern2 = Pattern.compile("^com\\.netease\\.cloudmusic\\.music\\.biz\\.sidebar\\.account\\.[a-z0-9]{1,2}$");
                    List<String> list = ClassHelper.getFilteredClasses(pattern, Collections.reverseOrder());
                    list.addAll(ClassHelper.getFilteredClasses(pattern2, Collections.reverseOrder()));
                    clazz = Stream.of(list)
                            .map(ClassHelper::getClassByXposed)
                            .filter(c -> Modifier.isPublic(c.getModifiers()))
                            .filter(m -> Modifier.isFinal(m.getModifiers()))
                            .filter(m -> !Modifier.isInterface(m.getModifiers()))
                            .filter(m -> !Modifier.isStatic(m.getModifiers()))
                            .filter(m -> !Modifier.isAbstract(m.getModifiers()))
                            .filter(c -> Stream.of(c.getDeclaredFields()).anyMatch(m -> m.getType() == int.class))
                            .filter(c -> Stream.of(c.getDeclaredFields()).anyMatch(m -> m.getType() == List.class))
                            .filter(c -> Stream.of(c.getDeclaredMethods()).anyMatch(m -> m.getReturnType() == List.class))
                            .filter(c -> Stream.of(c.getDeclaredMethods()).anyMatch(m -> m.getReturnType() == Throwable.class))
                            .findFirst()
                            .get();
                } catch (NoSuchElementException e) {
                    MessageHelper.sendNotification(context, MessageHelper.sidebarClassNotFoundCode);
                }
            }
            return clazz;
        }
    }

    /**
     * 评论
     */
    public static class CommentDataClass {
        private static Class<?> clazz;

        public static Class<?> getClazz() {
            if (clazz == null) {
                try {
                    Pattern pattern = Pattern.compile("^com\\.netease\\.cloudmusic\\.module\\.comment2\\.[a-z]\\.[a-z]$");
                    Pattern pattern2 = Pattern.compile("^com\\.netease\\.cloudmusic\\.music\\.biz\\.comment\\.[a-z]\\.[a-z]$");
                    Pattern pattern3 = Pattern.compile("^com\\.netease\\.cloudmusic\\.music\\.biz\\.comment\\.viewmodel\\.[a-z]$");
                    List<String> list = ClassHelper.getFilteredClasses(pattern, Collections.reverseOrder());
                    list.addAll(ClassHelper.getFilteredClasses(pattern2, Collections.reverseOrder()));
                    list.addAll(ClassHelper.getFilteredClasses(pattern3, Collections.reverseOrder()));
                    clazz = Stream.of(list)
                            .map(ClassHelper::getClassByXposed)
                            .filter(c -> Modifier.isPublic(c.getModifiers()))
                            .filter(m -> !Modifier.isInterface(m.getModifiers()))
                            .filter(m -> !Modifier.isStatic(m.getModifiers()))
                            .filter(m -> !Modifier.isAbstract(m.getModifiers()))
                            .filter(c -> Stream.of(c.getDeclaredFields()).anyMatch(m -> m.getType() == int.class))
                            .filter(c -> Stream.of(c.getDeclaredFields()).anyMatch(m -> m.getType() == List.class))
                            .filter(c -> Stream.of(c.getDeclaredFields()).anyMatch(m -> m.getType() == Intent.class))
                            .filter(c -> Stream.of(c.getDeclaredFields()).anyMatch(m -> m.getType() == String.class))
                            .filter(c -> Stream.of(c.getDeclaredFields()).anyMatch(m -> m.getType() == long.class))
                            .filter(c -> Stream.of(c.getDeclaredFields()).anyMatch(m -> m.getType() == boolean.class))
                            .findFirst()
                            .get();
                } catch (NoSuchElementException e) {
                    e.printStackTrace();
                }
            }
            return clazz;
        }
    }

    /**
     * 广告
     */
    public static class Ad {
        private static Class<?> adClazz;
        private static Class<?> clazz;

        public static Class<?> getClazz() {
            if (clazz == null) {
                adClazz = getClassByXposed("com.netease.cloudmusic.meta.Ad");
                try {
                    Pattern pattern = Pattern.compile("^com\\.netease\\.cloudmusic\\.module\\.ad\\.[a-z]$");
                    List<String> list = ClassHelper.getFilteredClasses(pattern, Collections.reverseOrder());
                    clazz = Stream.of(list)
                            .map(ClassHelper::getClassByXposed)
                            .filter(c -> Modifier.isPublic(c.getModifiers()))
                            .filter(m -> !Modifier.isInterface(m.getModifiers()))
                            .filter(m -> !Modifier.isStatic(m.getModifiers()))
                            .filter(m -> !Modifier.isAbstract(m.getModifiers()))
                            .filter(c -> Stream.of(c.getDeclaredMethods()).anyMatch(m -> m.getReturnType().getName().contains("VideoAdInfo")))
                            .filter(c -> Stream.of(c.getDeclaredMethods()).anyMatch(m -> m.getReturnType() == adClazz))
                            .findFirst()
                            .get();
                } catch (NoSuchElementException e) {
                    e.printStackTrace();
                }
            }
            return clazz;
        }

        public static List<Method> getAdMethod() {
            try {
                List<Method> methodList = Arrays.asList(getClazz().getDeclaredMethods());
                List<Method> hookMethodList = Stream.of(methodList)
                        .filter(m -> m.getReturnType().getName().contains("com.netease.cloudmusic.meta"))
                        .filter(m -> Stream.of(m.getParameterTypes()).anyMatch(c -> c == JSONObject.class))
                        .toList();
                hookMethodList.addAll(Stream.of(methodList)
                        .filter(m -> Stream.of(m.getParameterTypes()).anyMatch(c -> c.getName().contains("com.netease.cloudmusic.meta")))
                        .filter(m -> Stream.of(m.getParameterTypes()).anyMatch(c -> c == JSONObject.class))
                        .toList());
                return hookMethodList;
            } catch (Exception e) {
                return null;
            }
        }
    }

    public static class OKHttp3Response {
        private static Class<?> clazz;

        final Object okHttp3Response;

        public OKHttp3Response(Object okHttp3Response) {
            this.okHttp3Response = okHttp3Response;
        }

        static Class<?> getClazz(Context context) {
            if (clazz == null) {
                Pattern pattern = Pattern.compile("^okhttp3\\.[a-zA-Z]{1,8}$");
                List<String> list = ClassHelper.getFilteredClasses(pattern, Collections.reverseOrder());

                try {
                    clazz = Stream.of(list)
                            .map(ClassHelper::getClassByXposed)
                            .filter(c -> !Modifier.isAbstract(c.getModifiers()))
                            .filter(c -> Modifier.isPublic(c.getModifiers()))
                            .filter(c -> Modifier.isFinal(c.getModifiers()))
                            .filter(c -> c.getInterfaces().length == 1)
                            .filter(c -> c.getInterfaces()[0] == Closeable.class)
                            .filter(c -> Stream.of(c.getDeclaredFields()).anyMatch(m -> m.getType() == int.class))
                            .filter(c -> Stream.of(c.getDeclaredFields()).anyMatch(m -> m.getType() == String.class))
                            .filter(c -> Stream.of(c.getDeclaredFields()).anyMatch(m -> m.getType() == long.class))
                            .findFirst()
                            .get();
                } catch (Exception e) {
                    MessageHelper.sendNotification(context, MessageHelper.coreClassNotFoundCode);
                }
            }
            return clazz;
        }

        public Object getHeadersObject(Context context) throws IllegalAccessException, NullPointerException {
            Field[] fields = getClazz(context).getDeclaredFields();
            Field dataField = Stream.of(fields)
                    .filter(f -> Stream.of(f.getType()).anyMatch(pf -> pf == OKHttp3Header.getClazz(context)))
                    .filter(f -> Stream.of(f.getType().getDeclaredFields()).anyMatch(pf -> pf.getType() == String[].class))
                    .findFirst().get();

            dataField.setAccessible(true);
            return dataField.get(okHttp3Response);
        }
    }

    public static class OKHttp3Header {
        private static Class<?> clazz;

        final Object okHttp3Header;

        public OKHttp3Header(Object okHttp3Header) {
            this.okHttp3Header = okHttp3Header;
        }

        static Class<?> getClazz(Context context) {
            if (clazz == null) {
                Pattern pattern = Pattern.compile("^okhttp3\\.[a-zA-Z]{1,7}$");
                List<String> list = ClassHelper.getFilteredClasses(pattern, Collections.reverseOrder());

                try {
                    clazz = Stream.of(list)
                            .map(ClassHelper::getClassByXposed)
                            .filter(c -> !Modifier.isAbstract(c.getModifiers()))
                            .filter(c -> Modifier.isPublic(c.getModifiers()))
                            .filter(c -> Modifier.isFinal(c.getModifiers()))
                            .filter(c -> Stream.of(c.getDeclaredFields()).anyMatch(m -> m.getType() == String[].class))
                            .findFirst()
                            .get();
                } catch (Exception e) {
                    MessageHelper.sendNotification(context, MessageHelper.coreClassNotFoundCode);
                }
            }
            return clazz;
        }

        public String[] getHeaders(Context context) throws IllegalAccessException, NullPointerException {
            Field[] fields = getClazz(context).getDeclaredFields();
            Field dataField = Stream.of(fields)
                    .filter(f -> Stream.of(f.getType()).anyMatch(pf -> pf == String[].class))
                    .findFirst().get();

            dataField.setAccessible(true);
            return (String[]) dataField.get(okHttp3Header);
        }
    }

    /**
     * 获取请求返回
     */
    public static class HttpResponse {
        private static Class<?> clazz;
        private static Method getResultMethod;

        final Object httpResponse;

        public HttpResponse(Object httpResponse) {
            this.httpResponse = httpResponse;
        }

        static Class<?> getClazz(Context context) {
            if (clazz == null) {
                Pattern pattern;
                if (versionCode < 154)
                    pattern = Pattern.compile("^com\\.netease\\.cloudmusic\\.[a-z]\\.[a-z]\\.[a-z]\\.[a-z]$");
                else
                    pattern = Pattern.compile("^com\\.netease\\.cloudmusic\\.network\\.[a-z]\\.[a-z]\\.[a-z]$");
                List<String> list = ClassHelper.getFilteredClasses(pattern, Collections.reverseOrder());

                try {
                    clazz = Stream.of(list)
                            .map(ClassHelper::getClassByXposed)
                            .filter(c -> !Modifier.isAbstract(c.getModifiers()))
                            .filter(c -> Modifier.isPublic(c.getModifiers()))
                            .filter(c -> Modifier.isFinal(c.getModifiers()))
                            .filter(c -> c.getSuperclass() == Object.class)
                            .filter(c -> Stream.of(c.getDeclaredFields()).anyMatch(m -> m.getType() == OKHttp3Response.getClazz(context)))
                            .findFirst()
                            .get();
                } catch (Exception e) {
                    MessageHelper.sendNotification(context, MessageHelper.coreClassNotFoundCode);
                }
            }
            return clazz;
        }

        public Object getResponseObject(Context context) throws IllegalAccessException, NullPointerException {
            Field[] fields = getClazz(context).getDeclaredFields();
            Field dataField = Stream.of(fields)
                    .filter(f -> Stream.of(f.getType().getInterfaces()).anyMatch(i -> i == Closeable.class))
                    .filter(f -> Stream.of(f.getType().getDeclaredFields()).anyMatch(pf -> pf.getType().getName().startsWith("okhttp3")))
                    .findFirst().get();

            dataField.setAccessible(true);
            return dataField.get(httpResponse);
        }

        public Object getEapi(Context context) throws IllegalAccessException, NullPointerException {
            Field[] fields = getClazz(context).getDeclaredFields();
            Field dataField = Stream.of(fields)
                    .filter(c -> Modifier.isAbstract(c.getType().getModifiers()))
                    .filter(c -> c.getType().getSuperclass() == Object.class)
                    .filter(c -> Stream.of(c.getType().getDeclaredFields()).anyMatch(m -> m.getType().getName().startsWith("okhttp3")))
                    .findFirst().get();

            dataField.setAccessible(true);
            return dataField.get(httpResponse);
        }

        public static Method getResultMethod(Context context) {
            if (getResultMethod == null) {
                try {
                    List<Method> methodList = Arrays.asList(getClazz(context).getDeclaredMethods());
                    getResultMethod = Stream.of(methodList)
                            .filter(m -> m.getExceptionTypes().length == 2)
                            .findFirst()
                            .get();
                } catch (Exception e) {
                    MessageHelper.sendNotification(context, MessageHelper.coreClassNotFoundCode);
                }
            }
            return getResultMethod;
        }
    }

    public static class AegisConfig {
        public static Class<?> getClazz() {
            String name = resolvedClassMap != null ? resolvedClassMap.get(KEY_AEGIS_CLASS) : null;
            return name != null ? findClassIfExists(name, classLoader) : null;
        }

        public static String getMethodName() {
            return resolvedClassMap != null ? resolvedClassMap.get(KEY_AEGIS_METHOD) : null;
        }

        public static Class<?> getEncryptInterceptorClazz() {
            String name = resolvedClassMap != null ? resolvedClassMap.get(KEY_ENCRYPT_INTERCEPTOR) : null;
            return name != null ? findClassIfExists(name, classLoader) : null;
        }

        public static List<Class<?>> getEncryptInterceptorSubClazzList() {
            List<Class<?>> result = new ArrayList<>();
            String subs = resolvedClassMap != null ? resolvedClassMap.get(KEY_ENCRYPT_INTERCEPTOR_SUB) : null;
            if (subs != null && !subs.isEmpty()) {
                for (String name : subs.split(",")) {
                    Class<?> sub = findClassIfExists(name.trim(), classLoader);
                    if (sub != null) {
                        result.add(sub);
                    }
                }
            }
            return result;
        }
    }

    public static class ResponseConverter {
        private static Method convertMethod;
        private static boolean resolvedAttempted;

        public static Method getMethod() {
            if (!resolvedAttempted) {
                resolvedAttempted = true;
                String clsName = resolvedClassMap != null ? resolvedClassMap.get(KEY_RESPONSE_CONVERTER_CLASS) : null;
                String methodName = resolvedClassMap != null ? resolvedClassMap.get(KEY_RESPONSE_CONVERTER_METHOD) : null;
                if (clsName != null && methodName != null) {
                    Class<?> clazz = findClassIfExists(clsName, classLoader);
                    if (clazz != null) {
                        for (Method m : clazz.getDeclaredMethods()) {
                            Class<?>[] params = m.getParameterTypes();
                            if (m.getName().equals(methodName)
                                    && params.length == 2
                                    && "okhttp3.Response".equals(params[1].getName())
                                    && m.getReturnType() == String.class) {
                                convertMethod = m;
                                break;
                            }
                        }
                    }
                }
            }
            return convertMethod;
        }

        public static Class<?> getHttpRequestClazz() {
            Method m = getMethod();
            if (m != null && m.getParameterTypes().length >= 1) {
                return m.getParameterTypes()[0];
            }
            String reqCls = resolvedClassMap != null ? resolvedClassMap.get(KEY_HTTP_REQUEST_CLASS) : null;
            return reqCls != null ? findClassIfExists(reqCls, classLoader) : null;
        }
    }

    /**
     * 获取请求URL
     */
    public static class HttpUrl {
        private static Class<?> clazz;

        static Class<?> getClazz(Context context) {
            if (clazz == null) {
                Class<?> reqClazz = ResponseConverter.getHttpRequestClazz();
                if (reqClazz != null) {
                    clazz = reqClazz;
                    return clazz;
                }
                Pattern pattern;
                if (versionCode < 154)
                    pattern = Pattern.compile("^com\\.netease\\.cloudmusic\\.[a-z]\\.[a-z]\\.[a-z]\\.[a-z]$");
                else
                    pattern = Pattern.compile("^com\\.netease\\.cloudmusic\\.network\\.[a-z]\\.[a-z]\\.[a-z]$");
                List<String> list = ClassHelper.getFilteredClasses(pattern, Collections.reverseOrder());

                try {
                    clazz = Stream.of(list)
                            .map(ClassHelper::getClassByXposed)
                            .filter(c -> Modifier.isAbstract(c.getModifiers()))
                            .filter(c -> Modifier.isPublic(c.getModifiers()))
                            .filter(c -> c.getSuperclass() == Object.class)
                            .filter(c -> Stream.of(c.getDeclaredFields()).anyMatch(m -> m.getType().getName().startsWith("okhttp3")))
                            .findFirst()
                            .get();
                } catch (Exception e) {
                    MessageHelper.sendNotification(context, MessageHelper.coreClassNotFoundCode);
                }
            }
            return clazz;
        }

        public static Uri getUri(Context context, Object eapi) throws IllegalAccessException, NullPointerException {
            if (eapi == null)
                return null;
            Field uriField = XposedHelpers.findFirstFieldByExactType(eapi.getClass(), Uri.class);
            uriField.setAccessible(true);
            return (Uri) uriField.get(eapi);
        }
    }

    /**
     * 获取请求参数
     */
    public static class HttpParams {
        private static Class<?> clazz;
        private static Field paramsMap;

        static Class<?> getClazz(Context context) {
            if (clazz == null) {
                Class<?> httpReqClazz = ResponseConverter.getHttpRequestClazz();
                if (httpReqClazz != null) {
                    Class<?> cur = httpReqClazz;
                    while (cur != null && cur != Object.class) {
                        for (Field field : cur.getDeclaredFields()) {
                            Class<?> ft = field.getType();
                            if (!Modifier.isAbstract(ft.getModifiers())
                                    && Modifier.isPublic(ft.getModifiers())
                                    && Serializable.class.isAssignableFrom(ft)
                                    && Stream.of(ft.getDeclaredFields()).anyMatch(m -> m.getType() == LinkedHashMap.class)) {
                                clazz = ft;
                                return clazz;
                            }
                        }
                        cur = cur.getSuperclass();
                    }
                }
                Pattern pattern;
                if (versionCode < 154)
                    pattern = Pattern.compile("^com\\.netease\\.cloudmusic\\.[a-z]\\.[a-z]\\.[a-z]\\.[a-z]$");
                else
                    pattern = Pattern.compile("^com\\.netease\\.cloudmusic\\.network\\.[a-z]\\.[a-z]\\.[a-z]$");
                List<String> list = ClassHelper.getFilteredClasses(pattern, Collections.reverseOrder());

                try {
                    clazz = Stream.of(list)
                            .map(ClassHelper::getClassByXposed)
                            .filter(c -> Stream.of(c.getInterfaces()).anyMatch(i -> i == Serializable.class))
                            .filter(c -> !Modifier.isAbstract(c.getModifiers()))
                            .filter(c -> Modifier.isPublic(c.getModifiers()))
                            .filter(c -> Stream.of(c.getDeclaredFields()).anyMatch(m -> m.getType() == LinkedHashMap.class))
                            .findFirst()
                            .get();
                } catch (Exception e) {
                    MessageHelper.sendNotification(context, MessageHelper.coreClassNotFoundCode);
                }
            }
            return clazz;
        }

        static Field getParamsMapField(Context context) {
            if (paramsMap == null) {
                Field[] fields = getClazz(context).getDeclaredFields();
                paramsMap = Stream.of(fields)
                        .filter(c -> Stream.of(c.getType()).anyMatch(m -> m == LinkedHashMap.class))
                        .findFirst().get();
                paramsMap.setAccessible(true);
            }
            return paramsMap;
        }

        public static LinkedHashMap<String, String> getParams(Context context, Object eapi) throws IllegalAccessException, NullPointerException {
            Class<?> paramsClazz = getClazz(context);
            if (eapi == null || paramsClazz == null)
                return new LinkedHashMap<>();
            Object params = null;
            try {
                Field paramsField = XposedHelpers.findFirstFieldByExactType(eapi.getClass(), paramsClazz);
                paramsField.setAccessible(true);
                params = paramsField.get(eapi);
            } catch (Throwable ignored) {
            }
            if (params == null) {
                Class<?> cur = eapi.getClass();
                while (cur != null && cur != Object.class) {
                    Method[] methods = findMethodsByExactParameters(cur, paramsClazz);
                    if (methods != null && methods.length > 0) {
                        methods[0].setAccessible(true);
                        try {
                            params = methods[0].invoke(eapi);
                        } catch (Throwable ignored) {
                        }
                        break;
                    }
                    cur = cur.getSuperclass();
                }
            }
            if (params != null) {
                LinkedHashMap<String, String> map = (LinkedHashMap<String, String>) getParamsMapField(context).get(params);
                Uri uri = HttpUrl.getUri(context, eapi);
                if (uri != null) {
                    for (String name : uri.getQueryParameterNames()) {
                        String val = uri.getQueryParameter(name);
                        map.put(name, val != null ? val : "");
                    }
                }
                return map;
            }
            return new LinkedHashMap<>();
        }
    }

    /**
     * 拦截器
     */
    public static class HttpInterceptor {
        private static Class<?> clazz;
        private static List<Method> methodList;

        static Class<?> getClazz(Context context) {
            if (clazz == null) {
                String resolved = resolvedClassMap != null ? resolvedClassMap.get(KEY_HTTP_INTERCEPTOR) : null;
                if (resolved != null) {
                    clazz = findClassIfExists(resolved, classLoader);
                    if (clazz != null)
                        return clazz;
                }
                Pattern pattern;
                if (versionCode < 154)
                    pattern = Pattern.compile("^com\\.netease\\.cloudmusic\\.[a-z]\\.[a-z]\\.[a-z]");
                else
                    pattern = Pattern.compile("^com\\.netease\\.cloudmusic\\.network\\.[a-z]");
                try {
                    List<String> list = ClassHelper.getFilteredClasses(pattern, Collections.reverseOrder());
                    clazz = Stream.of(list)
                            .map(ClassHelper::getClassByXposed)
                            .filter(c -> c.getInterfaces().length == 1)
                            .filter(c -> Stream.of(c.getInterfaces()).anyMatch(i -> i.getName().contains("Interceptor")))
                            .filter(c -> !Modifier.isAbstract(c.getModifiers()))
                            .filter(c -> Modifier.isPublic(c.getModifiers()))
                            .filter(c -> Stream.of(c.getDeclaredMethods()).anyMatch(m -> m.getReturnType().getName().contains("Pair")))
                            .findFirst()
                            .get();
                } catch (Exception e) {
                    MessageHelper.sendNotification(context, MessageHelper.coreClassNotFoundCode);
                }
            }
            return clazz;
        }

        public static List<Method> getMethodList(Context context) {
            if (methodList == null) {
                methodList = new ArrayList<>();
                Class<?> target = getClazz(context);
                if (target != null) {
                    List<Method> fiveArgResponseMethods = Stream.of(target.getDeclaredMethods())
                            .filter(m -> m.getParameterTypes().length == 5)
                            .filter(m -> m.getReturnType().getName().contains("Response"))
                            .toList();
                    List<Method> withThrows = Stream.of(fiveArgResponseMethods)
                            .filter(m -> m.getExceptionTypes().length == 1)
                            .toList();
                    methodList.addAll(!withThrows.isEmpty() ? withThrows : fiveArgResponseMethods);
                }
            }
            return methodList;
        }
    }
}
