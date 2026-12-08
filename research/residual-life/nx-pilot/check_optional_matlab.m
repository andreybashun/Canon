% Optional inventory only. NOT TESTED IN MATLAB.
% Does not start COMSOL, solve a model, or read license files/settings.
% Finding mphstart on the MATLAB path does not establish license availability.

fprintf('MATLAB version: %s\n', version);

canon_mphstart_path = which('mphstart');
if isempty(canon_mphstart_path)
    fprintf('mphstart: not found on the current MATLAB path\n');
else
    fprintf('mphstart: %s\n', canon_mphstart_path);
end

fprintf('Java JVM available in this MATLAB session: %d\n', usejava('jvm'));
fprintf('Java desktop available in this MATLAB session: %d\n', usejava('desktop'));
fprintf('No COMSOL server or calculation was started.\n');
fprintf('Verify COMSOL products and version compatibility separately in the installed software.\n');

clear canon_mphstart_path;
