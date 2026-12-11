package com.raincat.dolby_beta.hook;

import android.content.Context;

import com.raincat.dolby_beta.helper.ClassHelper;

import java.lang.reflect.Method;
import java.util.List;

import de.robv.android.xposed.XC_MethodHook;
import de.robv.android.xposed.XposedBridge;
import de.robv.android.xposed.XposedHelpers;

/**
 * <pre>
 *     author : RainCat
 *     e-mail : nining377@gmail.com
 *     time   : 2021/09/13
 *     desc   : 绕过CDN责任链拦截器检测
 *     version: 1.0
 * </pre>
 */

public class CdnHook {
    public CdnHook(Context context, int versionCode) {
        if (versionCode < 138)
            return;
        List<Method> methods = ClassHelper.HttpInterceptor.getMethodList(context);
        if (methods == null || methods.isEmpty()) {
            XposedBridge.log("dolby_beta: CdnHook methods empty");
            return;
        }
        XposedBridge.log("dolby_beta: CdnHook hooked " + methods.size() + " method(s) on " + methods.get(0).getDeclaringClass().getName());
        for (Method m : methods)
            XposedBridge.hookMethod(m, new XC_MethodHook() {
                @Override
                protected void beforeHookedMethod(MethodHookParam param) throws Throwable {
                    super.beforeHookedMethod(param);
                    if (param.args != null && param.args.length > 2 && param.args[2] != null)
                        param.setResult(param.args[2]);
                }
            });
    }
}
