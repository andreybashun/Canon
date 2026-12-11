"""Environment-only probe. No DAS implementation or model is exercised."""
import hashlib, http.server, json, os, pathlib, platform, subprocess, sys, tempfile, threading
from importlib.metadata import version
from playwright.sync_api import sync_playwright

ROOT = pathlib.Path(__file__).resolve().parent
ABC = hashlib.sha256(b'abc').hexdigest()
HTML = '''<!doctype html><meta charset="utf-8"><title>DAS environment probe — not a prototype</title><canvas width="16" height="16"></canvas><script type="module">
import {marker} from './probe-module.js';
const gl = document.querySelector('canvas').getContext('webgl2', {antialias:false,preserveDrawingBuffer:true});
const result={local_module:marker===180,secure_context:isSecureContext,webgl2:!!gl};
if(gl){ const ext=gl.getExtension('WEBGL_debug_renderer_info');gl.clearColor(0.25,0.5,0.75,1);gl.clear(gl.COLOR_BUFFER_BIT);const px=new Uint8Array(4);gl.readPixels(0,0,1,1,gl.RGBA,gl.UNSIGNED_BYTE,px);Object.assign(result,{gl_version:gl.getParameter(gl.VERSION),renderer:ext?gl.getParameter(ext.UNMASKED_RENDERER_WEBGL):gl.getParameter(gl.RENDERER),pixel:Array.from(px),gl_error:gl.getError()}); }
try { const buf=await crypto.subtle.digest('SHA-256',new TextEncoder().encode('abc'));result.sha256=Array.from(new Uint8Array(buf),v=>v.toString(16).padStart(2,'0')).join(''); } catch(e){result.crypto_error=String(e)}
window.result=result;
</script>'''
class QuietHandler(http.server.SimpleHTTPRequestHandler):
    def log_message(self,*args): pass

def probe():
    result={'scope':'environment only; not DAS-NAV-01','python':platform.python_version(),'node':subprocess.check_output(['node','--version'],text=True).strip(),'playwright':version('playwright'),'os':platform.platform(),'attempts':[]}
    with tempfile.TemporaryDirectory() as tmp:
        p=pathlib.Path(tmp);(p/'index.html').write_text(HTML,encoding='utf8');(p/'probe-module.js').write_text('export const marker=180;\n',encoding='utf8')
        from functools import partial
        s=http.server.ThreadingHTTPServer(('127.0.0.1',0),partial(QuietHandler,directory=tmp));t=threading.Thread(target=s.serve_forever,daemon=True);t.start()
        url=f'http://127.0.0.1:{s.server_port}/'
        try:
            with sync_playwright() as w:
                for args in [[],['--use-angle=swiftshader','--enable-unsafe-swiftshader']]:
                    a={'args':args,'pageerrors':[],'external_requests':[]};result['attempts'].append(a)
                    try:
                        opts={'headless':True,'args':args}
                        if os.environ.get('CHROMIUM_PATH'): opts['executable_path']=os.environ['CHROMIUM_PATH']
                        b=w.chromium.launch(**opts);a['browser_version']=b.version
                        try:
                            page=b.new_page();page.on('pageerror',lambda e:a['pageerrors'].append(str(e)))
                            def route(r):
                                if r.request.url.startswith(url):r.continue_()
                                else:a['external_requests'].append(r.request.url);r.abort()
                            page.route('**/*',route);page.goto(url);page.wait_for_function('window.result !== undefined',timeout=10000);a['observed']=page.evaluate('window.result');v=a['observed'];a['status']='PASS' if v['local_module'] and v['secure_context'] and v['webgl2'] and v.get('sha256')==ABC and v.get('gl_error')==0 and all(abs(x-y)<=1 for x,y in zip(v.get('pixel',[]),[64,128,191,255])) and len(v.get('pixel',[]))==4 and not a['pageerrors'] and not a['external_requests'] else 'FAIL'
                        finally:b.close()
                    except Exception as e:a['status']='FAIL';a['error']=str(e)
                    if a['status']=='PASS':break
        finally:s.shutdown();s.server_close()
    result['three_r180_local_renderer']='NOT_RUN'
    result['windows']='NOT_RUN'
    result['das_nav_01']='NOT_RUN'
    return result
if __name__=='__main__':
    result=probe();print(json.dumps(result,indent=2,ensure_ascii=False));sys.exit(0 if any(a['status']=='PASS' for a in result['attempts']) else 1)
