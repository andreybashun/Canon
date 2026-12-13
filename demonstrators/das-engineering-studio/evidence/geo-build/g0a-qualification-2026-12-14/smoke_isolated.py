import sys, sysconfig, os, platform, importlib.metadata as md, sqlite3, json, hashlib, pathlib, struct
# Disable site hooks with -I -S; add only the pinned venv's package directory.
sys.path.append(str(pathlib.Path(sys.executable).parent.parent/'lib'/'python3.13'/'site-packages'))
assert (platform.python_version(),md.version('cadquery-ocp'),md.version('numpy'))==('3.13.5','7.9.3.1.1','2.3.5')
import OCP
from OCP import Standard
import numpy as np
from vtkmodules.vtkCommonCore import vtkVersion
# Only runtime/version and scalar/library arithmetic; no CAD geometry.
print('OCP version:', getattr(OCP,'__version__',None), flush=True)
print('Standard version attributes:', [a for a in dir(Standard) if 'Version' in a],flush=True)
print('VTK runtime:',vtkVersion.GetVTKVersion(),flush=True)
assert np.array([1,2,3],dtype=np.int64).dot(np.array([4,5,6],dtype=np.int64))==32
con=sqlite3.connect(':memory:'); assert con.execute('select 40+2').fetchone()[0]==42
ocp_version=getattr(OCP,'__version__',None)
# OCP's __version__ is the binding's reported OCCT version; verify loaded native lib names separately.
paths=sorted({line.split(maxsplit=5)[5].strip() for line in pathlib.Path('/proc/self/maps').read_text().splitlines() if len(line.split(maxsplit=5))==6 and line.split(maxsplit=5)[5].startswith('/')})
# Only program/library mappings, no unrelated files.
paths=[p for p in paths if '.so' in os.path.basename(p) or p==os.path.realpath(sys.executable)]
pathlib.Path('loaded_isolated_paths.txt').write_text('\n'.join(paths)+'\n')
print(json.dumps({'python':platform.python_version(),'executable':sys.executable,'real_executable':os.path.realpath(sys.executable),'abi':sysconfig.get_config_var('SOABI'),'extension_suffix':sysconfig.get_config_var('EXT_SUFFIX'),'arch':platform.machine(),'pointer_bits':struct.calcsize('P')*8,'glibc':platform.libc_ver(),'kernel':platform.release(),'ocp_binding_reported_version':ocp_version,'ocp_file':OCP.__file__,'numpy':np.__version__,'numpy_file':np.__file__,'vtk_runtime':vtkVersion.GetVTKVersion(),'sqlite_runtime':sqlite3.sqlite_version,'sqlite_compile_options':[x[0] for x in con.execute('pragma compile_options')],'numpy_dot':32,'sqlite_select':42,'mapped_program_files':len(paths),'native_occt_filenames':[os.path.basename(p) for p in paths if '/libTK' in p][:15]},sort_keys=True))
