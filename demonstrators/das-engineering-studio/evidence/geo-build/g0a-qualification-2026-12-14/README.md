# 08.1 → 01 — G0-A: фактическая квалификация альтернативной среды

Дата проекта: 14.12.2026. Статус G0A_FAIL_INTEGRITY_BLOCKED_FREEZE / G1_NOT_RUN / G2_G7_HOLD / P0_ACTIVE / HOME_RUN_HOLD. Вход B 14a85780fa6afdef5488b8148cf819d50c55e530; A bd0bc47ccb18797c308f946c3e655b684c6d43a9. Обязательное [решение 01](https://github.com/andreybashun/Canon/blob/e2e565df14c9bc1cd398cc3447d891dc90fdd319/docs/checks/01-02-04-05-sync-and-g0-alternate-qualification-2026-12-14.md), blob fca480c56b92f2523418b4a6510873fb99d3df2b; [окончательный контракт 02](https://github.com/andreybashun/Canon/blob/909123f78fe7471bbd381053befad744d02450e8/docs/interfaces/geo-build/v0.1/GEO-RELEASE-DELTA-ADDENDUM.md), blob 6a46c8740415823a4b772cf6698481781ca40a73. Исторический G0 не изменять.

## Actual / expected
- Python 3.13.5, cadquery-ocp 7.9.3.1.1, NumPy 2.3.5 совпадают с разрешённым кандидатом. OCP import и Standard, NumPy, VTK 9.6.2, SQLite 3.46.1 работают; OCP сообщает 7.9.3.1, загруженные библиотеки OCCT имеют SONAME 7.9.3, включая TKernel. ABI cpython-313-x86_64-linux-gnu, ELF64 x86-64, glibc 2.41, Debian 13.3. Runtime smoke PASS в проверенной области; 32/42 expected/actual. Не квалификация CAD или общего G1 runtime.
- 14 distributions в объявленном активном dependency closure (включая инструмент packaging); 4 724 RECORD-listed файла, 1 098 897 181 B, все существующие файлы прочитаны и хешированы. 3 122 совпадения с RECORD, 1 601 без исходного хеша, один MISMATCH. Все активные version requirements выполнены; installed-file digests не wheel hashes и не независимый образ. Дополнительно хешированы 1 301 файл stdlib и CPython executable.
- FAIL: matplotlib 3.10.8 / matplotlib/__init__.py: RECORD size 55823, actual 72164; expected SHA-256 c6c47d1ecf25d7934f38c8a55c3b8e116d41aa08d8ecfa82f6ae8af589216a3a, actual 83418d1cef777f4f6beb4e4a53342159b55c658de627a7e01cf584b4717cc2e5. Причина модификации UNKNOWN; не утверждается вредоносность. VTK требует matplotlib, поэтому исключать зависимость из квалификации нельзя.
- В обычном импорте 242 mapped program/native paths, в отдельном изолированном -I -S импорте с явным site-packages — 162. Readelf обработал 162, 151 DT_NEEDED name разрешены в множестве загруженных библиотек, unresolved=[]; PASS_LIMITED только для данного smoke, не полный runtime closure будущего G1. Dpkg -S не подтверждает ownership загруженного /usr/lib/x86_64-linux-gnu/libexpat.so.1.10.2; libexpat1 2.8.3-1~deb13u1 перечисляет libexpat.so.1.12.3. OPEN provenance; symlink libexpat.so.1 указывает на 1.10.2. Никаких изменений библиотек.
- Лицензии: metadata 14 distributions и хеши доступных license files, 23 OS copyright refs (включая возможные дубли package names), OCP auditwheel SBOM 19 entries, 0 explicit component licenses. Complete native license closure OPEN. Наличие metadata не равно юридической проверке/праву redistribution.
- BLOCKED_FREEZE: исходные wheels необходимого стека не обнаружены в проверенных каталогах, найдены только pip/setuptools системные wheels. PyPI DNS failure. Полный независимо проверяемый frozen runtime artifact не доступен; независимое восстановление NOT_RUN. Не смешивать снимок файлов с образом восстановления; архив ниже — evidence only, не среда. Нет подтверждённого идентификатора неизменяемого образа. Установка, модификация среды и новая покупка не выполнялись.

## Команды воспроизведения
В копии каталога на согласованной Linux-среде, не перезаписывая исторические receipts:
```sh
python -B run_bounded_initial.py smoke python -B -I smoke.py
python -B run_bounded.py smoke2 python -B -I smoke.py
python -B run_bounded.py integrity python -B -I integrity.py
python -B run_bounded.py smoke_isolated python -B -I -S smoke_isolated.py
python -B run_bounded.py native_freeze python -B -I native_freeze.py
sha256sum *.py *.json *.stdout
```
Первый монитор пропустил прямого потомка в RSS sample; повтор smoke2 выполнен после исправления монитора, исходный результат сохранён. Изоляция -I -S выбрана для выявления site startup effects, не как смена стека. Все пять команд завершились exit 0 (probe execution, не G0 PASS). Последовательность соответствует выполнению; повтор на другой машине не обещает совпадения RSS/времени/хешей.

## R0
| Проверка | Wall s | Sampled tree RSS B | Scratch file B |
|---|---:|---:|---:|
| smoke (initial, неполный sampler) | 2.655161 | 98152448 | 27148 |
| smoke2 | 2.49005 | 441454592 | 38825 |
| integrity | 5.4548 | 206114816 | 1710269 |
| smoke_isolated | 1.275464 | 370290688 | 1728124 |
| native_freeze | 1.65607 | 201162752 | 2377061 |

960 MiB RLIMIT_AS для worker/inherited, 25 ms RSS sampling, wall/scratch checks. R0 1 GiB/600 s/2 GiB не превышены по наблюдаемым значениям; суммарный peak не доказан непрерывно для коротких descendants readelf/dpkg; sampling и per-process AS не равны hard aggregate RSS cap. Для single worker sum of individual high-water marks — дополнительная оценка; не применять как гарантию к произвольному многопроцессному дереву. Ноль структурных узлов. 28 BASE NOT_RUN, G1/CAD-C04 NOT_RUN, G2–G7 HOLD, прежние T01–20 и архив 39/39 неизменны.

## Пакет свидетельств
В Git помещены шесть исходников probe, пять исходных resource receipts, три stdout и точный repository_manifest.json. Все 15 файлов сверены с локальными Git blob SHA. Манифест содержит file-level evidence digests, версии/active requirements, package manifest digests, OS/native summary, фактические расхождения и resource summary. SHA-256 repository_manifest.json fd22197e13a4b1f76687009d457ef058582ca60f305da4bccce47cc550ab8f7d.

Полный ZIP G0-A-2026-12-14-full-evidence.zip, 425036 B, SHA-256 4ad3208280fcbc2e288207f8a84482415e135a3c0bd685b472c29345b148e456, 34 files, zip CRC test PASS. Он отдельно предъявлен владельцу как downloadable evidence в чате; в этот Git commit не включены большие файловые манифесты и raw readelf dump (ограничение переноса файлов из текущей среды в GitHub). Полный archive содержит точный installed_files.json, integrity_summary.json, native_freeze_manifest.json, readelf raw и остальные logs; их SHA-256 закреплены в repository_manifest.json. Архив не содержит бинарных файлов библиотек или шрифтов и не является frozen environment. Не объявлять независимое повторение проведённым.

## Выход 01
Runtime подтверждён в scope, но обязательные integrity/freeze условия не выполнены; G0-A не принят исполнителем как PASS. Требуется точный independently retrievable runtime artifact/wheelhouse с подтверждёнными версиями/хешами и лицензиями, разрешение несоответствия matplotlib и provenance expat, проверка независимого восстановления и достоверного ресурсного контроля. Повторять неизменённую проверку без нового основания не требуется. Не запускать G1 до отдельной приёмки 01. Домашний ресурс 4/5, №5 резерв. Нет новых исследований, merge, изменений A/02/04/05 или G2–G7.
