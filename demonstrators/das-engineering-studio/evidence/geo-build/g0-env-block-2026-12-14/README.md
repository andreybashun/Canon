# 08.1 → 01 — GEO-BUILD G0/R0: фактический входной блок
Дата проекта 14.12.2026. Статус G0_BLOCKED_ENVIRONMENT / G1_NOT_RUN / G2_G7_HOLD / P0_ACTIVE / HOME_RUN_HOLD. Это протокол входной диагностики, не результат CAD или приёмка G1.

## Основания и контроль Git
- B до записи: d6ebd29ed29a8463ec9fe3ccd68554bd689ffa9c; A bd0bc47ccb18797c308f946c3e655b684c6d43a9; 01 57670af5fe12cd8963ffce2c39c48f9407181b8b. HEAD проверены через GitHub.
- Контракт 02: 53f8d25e6038e50fb898e88a55f6075b7e8519c6, README blob 110d3da0c51c87e2c977533db83bde7cf50b967f, паспорт 6871880f27055eab66b343eddfdb4c3da92980e3, матрица f561100db2ff856ccb14b010575df34adf226c9b.
- Разрешение 01: dfc8927acf3b3f2ad2f0c85eae81b68a1fbfb8c5, docs/checks/01-08-geo-build-plan-acceptance-g0-g1-density-repeatability-2026-12-14.md, blob 6d64927acd49f87ac376d70ea0634c58b570ba5b, §6: только уже разрешённая среда Codex; при несовместимости остановить, не выполнять silent fallback.
- Уточнение выпуска: 4ff596161b98f9242ab3fd4eadabbcbf7bff1c57, docs/checks/01-geo-release-delta-clarification-2026-12-14.md, blob 860f13b383d65cc33fcceea809d80f3b2a561496. CAD+STEP+DAS+Delta_cert — будущий состав; не выпущен.

## Фактический результат
Инструмент запуска согласованной рабочей среды Codex в текущем чате недоступен. Выполнен только read-only probe доступной среды ChatGPT (не Codex worker), без импортов OCP, установок, вычисления R/C, CAD-экспорта, рабочих изменений или домашнего ПК. Наличие установленного пакета не означает загрузку/совместимость ABI. CPython 3.13.5, cadquery-ocp 7.9.3.1.1, NumPy 2.3.5 вместо кандидатов 3.10.1 / 7.8.1.1 / 1.26.4; Python 3.10 не найден на PATH, wheelhouse не найден в четырёх проверенных каталогах. Не утверждается отсутствие согласованной среды вне чата. VTK 9.6.2, SQLite 3.46.1; dependency metadata и лицензии в receipt.json. SHA-256 RECORD/WHEEL/License metadata относятся к тексту установленных метаданных, не к полным wheel-артефактам или установленным библиотекам. OCCT runtime, полный transitive lock, лицензии всех бинарных зависимостей и wheel hashes остаются неизвестными. G0 несовместим с закреплёнными кандидатами, не выполнен полный freeze. Код диагностики намеренно маркирует этот scope BLOCKED_ENVIRONMENT; не универсальный gate для иной среды.

## Воспроизведение конкретного диагностического прогона
В этом каталоге, на Linux с доступным Python:
```sh
/usr/bin/time -f 'wall_seconds=%e\npeak_rss_KiB=%M\nexit_status=%x' -o timing.txt timeout 30s python -B preflight.py > receipt.json
sha256sum preflight.py receipt.json timing.txt
```
Не перезаписывать исторический receipt: воспроизводить в копии каталога. Хеши зависят от фактического снимка, измерения ресурсов не должны совпадать побайтно между прогонами. Команда завершилась с exit=0 (probe выполнен), а не G0 PASS.
- wall 1.10 s, peak RSS 96908 KiB по GNU time; Python self RSS 96780 KiB. Только один вычислительный процесс, timeout wrapper; не измерение суммарного одновременного RSS всей среды и не ресурсный сертификат G1.
- 0 структурных узлов, 0 CAD/CAE/Lean/UI/блокчейн прогонов; scratch для трёх файлов, общий размер каталога по du -sb 6050 bytes (включая directory overhead). Лимиты R0 не изменены.
- SHA-256 preflight.py: 6cfc1f1d9f901c71a837f2a3f390102b97d37997a8b93703375096be41551321
- SHA-256 receipt.json: 633abee0935771968f5fe0149ebafbaf43fb1c691708c5189c604c93ea66752e
- SHA-256 timing.txt: b1cb51b57be77d200d847a6b2010a51e2c2cb9cede4356035fa701d3ef517bae

## Матрица actual / expected
| Контроль | Expected | Actual / status |
| --- | --- | --- |
| G0 availability probe | фактические метаданные | PASS только probe |
| G0 environment/freeze | согласованный доступный стек, lock, hashes | BLOCKED_ENVIRONMENT; три несовпадения, Codex worker недоступен |
| G1 R | точный рецепт и квалифицированные предикаты | NOT_RUN; не реализованы в данной попытке |
| G1 C | 12 occurrence, selectors, CAD/STEP, evidence | NOT_RUN; C не квалифицирован |
| CAD-C01…07 | фактические свидетельства | NOT_RUN, включая C04 |
| GEO-FILL/BOUNDARY | фактическая проверка | NOT_RUN; прежняя аналитическая оценка 01 не переобъявляется новым результатом |
| 28 baseline | B01–06, IF01–06, TX01–10, ST01–03, ST-N4/6/7 | все NOT_RUN; исходная матрица неизменна |
| T01–20 | прежние свидетельства | неизменны |

OPEN: фактическая доступность согласованной рабочей среды Codex, полная воспроизводимая среда и wheelhouse; весь G1, включая CAD-C04, независимую квалификацию C и Delta_cert. Требуется предоставить доступ к уже разрешённой среде либо отдельное решение 01 о новом стеке/среде, без расширения этапа. Не считать 02/04/05 блоком этого запуска. Остановка по §6; не использовать домашний резерв №5. Только доказательная запись в B, не merge, не изменение A и не активация CI намеренно.
