# LOCAL_CHECKPOINT · P1–P3 · 13 декабря 2026

Вход B `bc9c64c2edafbd25d91a76fa71b4860c09b21329` → fast-forward до `bdc86c003edef10a4f7912dd2fddc8f57483ad59`. Только четыре новых документа. Локальная инструкция README и файлы Start-DAS-Studio.cmd, tools/launch_studio.py сверены до и после, оставлены вне поставки. A bd0bc47 не изменялся.

Проверенный код [7c36c736813abb97979051d5dc08a27b0ac2d8d6](https://github.com/andreybashun/Canon/commit/7c36c736813abb97979051d5dc08a27b0ac2d8d6), дерево studio `139b5e69f0d699ff84c94a89d76b2d9404016a30`. Коммит отчёта добавляет tests/xref.mjs и свидетельства. Решение 01 08636f0, приёмка 6752021, [маршрут 06](https://github.com/andreybashun/Canon/blob/39bf3d9c8bf19171085e6eb8593e12aec0ae6007/docs/06-DAS-XREF-01-ROUTE.md). Статус независимой приёмки OPEN.

- P1. .gitattributes, [local-sources.js](studio/local-sources.js), [копии](studio/data/xref/) fixture, intervention-receipt, control-result, context. Для каждого сохранены исходный путь, repo, ref, blob и SHA-256. Байты сверены с blob при импорте и тестировании. xref-ui.js проверяет SHA-256 в браузере. Мастер в каталог HTTP не помещён.
- P2. index.html, app.js, studio.css и xref-local.js. «Запись I / EC» → tick → один из четырёх слоёв. Источники раскрываются по указателям. Раздельные TEST-TREE и AIR-T1. Поиск в дереве и осмотр без смены агрегатного фильтра. PN и slot UNKNOWN.
- P3. section-view.js, app.js и те же панели. Общая сетка, ввод метров и ± 1/8 выбранной ячейки, осевой и нормальный вид с базисом и линейкой. Форма аннотации O0 с ручным подтверждением в памяти вкладки. Нет переноса TEST-PIT в G7. Проверка расхождения одиночного выбора поверхности D20, ограничение рамки. Погрешность на границе остаётся OPEN.

## Воспроизведение и результаты

Из каталога демонстратора с Node 24, playwright-core и Edge запустить `python -m http.server 8081 --bind 127.0.0.1 --directory studio`. В другом терминале `node tests/xref.mjs evidence/local-replay http://127.0.0.1:8081/` и `node tests/normal-section.mjs evidence/section-replay http://127.0.0.1:8081/`. Нужны новые каталоги вывода. В прогонах использованы свободные loopback-порты, Windows, Edge и Quadro 600. Время, версии, URL, хеши и журнал в [receipt](evidence/xref-local-01/receipt.json).

| Действие | Ожидание | Факт |
|---|---|---|
| ATA 57, FRAME-R, PANEL-R/IN, exterior | Раздельные стороны, без потери внешних ролей | PASS. SKIN-R-001, SURF-R-OUT/IN, AIR-PATCH и AIR-ENV |
| Выбор 344541 и 61, скрыть 61, refine | Согласие на скрытые листья, старые адреса и 8 детей | PASS. [9 листьев, 8 скрыто](evidence/xref-local-01/guard.jpg), +72 узла v2→v3, пояс 49 отдельно, восстановление обычным выбором |
| I 0→1→2→1→0 | Только доступное знание, исходные D и C сохранены | PASS. [0](evidence/xref-local-01/models-0.jpg) O0 и D@1 UNKNOWN, [1](evidence/xref-local-01/models-1.jpg) C@1 (700,1000), снятие (100,0), [2](evidence/xref-local-01/models-2.jpg) D@2 (200,0) и до (800,1000) мкм. Сравнены полные срезы и хеши всех слоёв при возврате. Показ существующего результата |
| [Отказ G7](evidence/xref-local-01/refusal.jpg), навигация, сохранение I | Черновик остаётся в исходном контексте | PASS. Без подтверждения записи нет, с подтверждением demo_annotation v1. Не измерение и не квалификация |
| [Осевой вид](evidence/xref-local-01/axis.jpg) и ввод | XY/XZ/YZ, обратимый шаг, неизменные адреса | PASS. Возврат камеры и ядра. Искусственное несовпадение ID D20 отвергнуто, численная граница не аттестована |
| Нормальный вид | Рамка, выбор, скрытие, возврат, D20, отказ D21 | PASS. [Первый прогон](evidence/xref-normal/protocol.json) с задержкой, [повтор](evidence/xref-normal-02/protocol.json), [снимок](evidence/xref-normal-02/depth20.png). Оба достигли 34454107664315063732, v16, 273 узла |

Эти проверки представления не закрывают перечень T. Авторизация и RETURN_READY ложны, инженерная оценка, физическая связь и квалификация открыты. В трассе Edge есть внешний запрос Kaspersky. T20 требует отдельного учёта, защита сохранена. Ресурс Codex с 02:47 МСК до публикации, первый цикл разработки, один маршрут и два запуска нормального сечения. Ручные часы и квота не измерялись. Исследования и домашние окна №4/5 не использованы.
