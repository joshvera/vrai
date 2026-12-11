| case | names | K | one copy | naive | lockstep | purge |
|---|---|---|---|---|---|---|
| local | 2 | 3 | 136 (0.02 s) | 389,376 (0.66 s) | 544 (0.04 s) | 136 (0.03 s) |
| local | 2 | 4 | 200 (0.02 s) | 9,759,376 (14.72 s) | 800 (0.04 s) | 200 (0.02 s) |
| local | 3 | 3 | 472 (0.02 s) | 10,240,000 (9.88 s) | 3,776 (0.07 s) | 472 (0.03 s) |
| local | 3 | 4 | 760 (0.03 s) | 28,663,902 (39.62 s), OOM | 6,080 (0.07 s) | 760 (0.03 s) |
| global | 2 | 3 | 468 (0.04 s) | 366 (0.04 s), violated | 55 (0.03 s), violated | 37 (0.02 s), violated |
| global | 2 | 4 | 660 (0.03 s) | 366 (0.04 s), violated | 55 (0.03 s), violated | 37 (0.02 s), violated |
| global | 3 | 3 | 2,664 (0.05 s) | 755 (0.04 s), violated | 93 (0.03 s), violated | 60 (0.02 s), violated |
| global | 3 | 4 | 3,960 (0.05 s) | 755 (0.04 s), violated | 93 (0.03 s), violated | 60 (0.02 s), violated |
| bug | 2 | 3 | — | 267 (0.04 s), violated | 39 (0.04 s), violated | 29 (0.02 s), violated |
| bug | 2 | 4 | — | 267 (0.03 s), violated | 39 (0.03 s), violated | 29 (0.02 s), violated |
| bug | 3 | 3 | — | 527 (0.04 s), violated | 63 (0.03 s), violated | 45 (0.03 s), violated |
| bug | 3 | 4 | — | 527 (0.04 s), violated | 63 (0.03 s), violated | 45 (0.02 s), violated |
