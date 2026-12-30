# Test262 coverage by area

[All proof results](../test262/coverage.md) · [Source counts](areas.json) · [CI performance](README.md)

![Matched files, change and remaining work by area](areas.svg)

## Latest changes

At milestone #60 (50238 files and 96701 modes), **50,238 of 54,112 files** matched in all required modes. Change is the difference from #59. Files left include engine differences, missing diagnostics and cases without a proof.

| Area | Matched | Change | Left | Total | Share |
| --- | ---: | ---: | ---: | ---: | ---: |
| Expected errors | 4,826 | 0 | 61 | 4,887 | 98.75% |
| Destructuring | 6,904 | 0 | 3 | 6,907 | 99.96% |
| Class syntax | 3,647 | 0 | 47 | 3,694 | 98.73% |
| Function syntax | 1,397 | 0 | 3 | 1,400 | 99.79% |
| Other expressions | 3,261 | 0 | 201 | 3,462 | 94.19% |
| Other statements | 2,020 | 0 | 33 | 2,053 | 98.39% |
| Modules and imports | 499 | 0 | 13 | 512 | 97.46% |
| Other language | 1,133 | 0 | 158 | 1,291 | 87.76% |
| Object and Reflect | 3,568 | 0 | 0 | 3,568 | 100.00% |
| Proxy | 310 | 0 | 1 | 311 | 99.68% |
| Array | 3,042 | 0 | 52 | 3,094 | 98.32% |
| Buffers and typed data | 3,411 | 0 | 141 | 3,552 | 96.03% |
| String | 1,199 | +37 | 39 | 1,238 | 96.85% |
| RegExp | 1,598 | +13 | 107 | 1,705 | 93.72% |
| Promise | 620 | 0 | 116 | 736 | 84.24% |
| Iterators | 602 | 0 | 246 | 848 | 70.99% |
| Map and Set families | 817 | 0 | 0 | 817 | 100.00% |
| Temporal | 3,744 | +183 | 884 | 4,628 | 80.90% |
| Date | 609 | 0 | 5 | 614 | 99.19% |
| Number, BigInt and Math | 730 | 0 | 14 | 744 | 98.12% |
| Other built-ins | 1,876 | 0 | 85 | 1,961 | 95.67% |
| Internationalization | 2,794 | +111 | 642 | 3,436 | 81.32% |
| Annex B | 990 | +29 | 69 | 1,059 | 93.48% |
| Staging and harness | 641 | +65 | 954 | 1,595 | 40.19% |

## Matched files by milestone

The horizontal axis advances by milestone. The time between milestones varies. A shared semantic rule can cover thousands of related inputs at once, so the rate can change sharply.

| Area | #0 | #1 | #2 | #3 | #4 | #5 | #6 | #7 | #8 | #9 | #10 | #11 | #12 | #13 | #14 | #15 | #16 | #17 | #18 | #19 | #20 | #21 | #22 | #23 | #24 | #25 | #26 | #27 | #28 | #29 | #30 | #31 | #32 | #33 | #34 | #35 | #36 | #37 | #38 | #39 | #40 | #41 | #42 | #43 | #44 | #45 | #46 | #47 | #48 | #49 | #50 | #51 | #52 | #53 | #54 | #55 | #56 | #57 | #58 | #59 | #60 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Expected errors | 0 | 23 | 359 | 719 | 782 | 2,638 | 3,484 | 4,538 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 |
| Destructuring | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5,922 | 6,317 | 6,469 | 6,885 | 6,885 | 6,885 | 6,885 | 6,885 | 6,885 | 6,885 | 6,885 | 6,885 | 6,885 | 6,885 | 6,885 | 6,885 | 6,885 | 6,885 | 6,885 | 6,885 | 6,887 | 6,887 | 6,887 | 6,887 | 6,887 | 6,887 | 6,887 | 6,887 | 6,890 | 6,890 | 6,890 | 6,890 | 6,890 | 6,890 | 6,890 | 6,890 | 6,890 | 6,890 | 6,890 | 6,890 | 6,890 | 6,890 | 6,890 | 6,890 | 6,890 | 6,904 | 6,904 | 6,904 | 6,904 | 6,904 | 6,904 | 6,904 | 6,904 |
| Class syntax | 0 | 0 | 0 | 0 | 0 | 571 | 810 | 810 | 810 | 1,224 | 2,519 | 3,205 | 3,205 | 3,205 | 3,333 | 3,423 | 3,486 | 3,564 | 3,575 | 3,579 | 3,579 | 3,579 | 3,579 | 3,588 | 3,588 | 3,588 | 3,588 | 3,588 | 3,589 | 3,589 | 3,589 | 3,589 | 3,589 | 3,589 | 3,613 | 3,621 | 3,621 | 3,621 | 3,621 | 3,622 | 3,622 | 3,622 | 3,622 | 3,622 | 3,622 | 3,622 | 3,622 | 3,622 | 3,622 | 3,623 | 3,623 | 3,623 | 3,623 | 3,647 | 3,647 | 3,647 | 3,647 | 3,647 | 3,647 | 3,647 | 3,647 |
| Function syntax | 0 | 0 | 0 | 0 | 0 | 0 | 32 | 32 | 32 | 32 | 308 | 711 | 711 | 711 | 750 | 785 | 785 | 877 | 893 | 893 | 893 | 893 | 893 | 893 | 893 | 893 | 893 | 893 | 894 | 1,071 | 1,073 | 1,073 | 1,123 | 1,123 | 1,123 | 1,123 | 1,123 | 1,123 | 1,340 | 1,340 | 1,340 | 1,340 | 1,340 | 1,340 | 1,340 | 1,340 | 1,340 | 1,340 | 1,368 | 1,372 | 1,372 | 1,372 | 1,372 | 1,390 | 1,396 | 1,397 | 1,397 | 1,397 | 1,397 | 1,397 | 1,397 |
| Other expressions | 0 | 1 | 1 | 1 | 1 | 1 | 1 | 2 | 166 | 351 | 439 | 628 | 634 | 866 | 1,824 | 2,406 | 2,564 | 2,713 | 2,713 | 2,713 | 2,713 | 2,716 | 2,722 | 2,722 | 2,722 | 2,722 | 2,722 | 2,722 | 2,722 | 2,722 | 2,722 | 2,771 | 2,777 | 2,841 | 2,847 | 2,915 | 3,031 | 3,178 | 3,178 | 3,178 | 3,178 | 3,178 | 3,178 | 3,178 | 3,178 | 3,178 | 3,178 | 3,178 | 3,186 | 3,193 | 3,193 | 3,193 | 3,193 | 3,222 | 3,259 | 3,261 | 3,261 | 3,261 | 3,261 | 3,261 | 3,261 |
| Other statements | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 392 | 392 | 933 | 1,144 | 1,170 | 1,289 | 1,289 | 1,289 | 1,289 | 1,289 | 1,289 | 1,361 | 1,435 | 1,483 | 1,499 | 1,510 | 1,546 | 1,596 | 1,649 | 1,703 | 1,738 | 1,908 | 1,908 | 1,908 | 1,908 | 1,908 | 1,908 | 1,908 | 1,908 | 1,908 | 1,908 | 1,908 | 1,915 | 1,915 | 1,915 | 1,915 | 1,915 | 1,915 | 1,915 | 1,915 | 1,915 | 1,919 | 1,919 | 1,919 | 2,020 | 2,020 | 2,020 | 2,020 | 2,020 | 2,020 | 2,020 | 2,020 | 2,020 | 2,020 |
| Modules and imports | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 327 | 358 | 358 | 383 | 383 | 383 | 383 | 383 | 383 | 383 | 383 | 383 | 383 | 383 | 383 | 383 | 383 | 383 | 383 | 383 | 383 | 383 | 383 | 383 | 383 | 383 | 468 | 487 | 498 | 499 | 499 | 499 | 499 | 499 | 499 | 499 | 499 | 499 | 499 | 499 | 499 | 499 | 499 | 499 | 499 | 499 | 499 | 499 | 499 | 499 |
| Other language | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 | 8 | 12 | 12 | 330 | 330 | 330 | 393 | 393 | 393 | 393 | 393 | 393 | 393 | 393 | 393 | 393 | 393 | 393 | 393 | 558 | 628 | 628 | 628 | 717 | 765 | 765 | 858 | 858 | 858 | 858 | 858 | 858 | 858 | 858 | 858 | 858 | 858 | 858 | 926 | 926 | 926 | 962 | 1,133 | 1,133 | 1,133 | 1,133 | 1,133 | 1,133 | 1,133 | 1,133 |
| Object and Reflect | 0 | 8 | 8 | 124 | 165 | 166 | 200 | 202 | 202 | 202 | 1,583 | 2,015 | 2,392 | 2,495 | 2,815 | 2,815 | 2,815 | 2,815 | 2,815 | 2,815 | 2,815 | 2,831 | 2,831 | 2,831 | 2,831 | 2,831 | 2,831 | 2,831 | 2,831 | 2,831 | 2,831 | 2,831 | 2,831 | 2,831 | 3,009 | 3,078 | 3,328 | 3,480 | 3,480 | 3,480 | 3,480 | 3,480 | 3,480 | 3,480 | 3,480 | 3,496 | 3,528 | 3,564 | 3,568 | 3,568 | 3,568 | 3,568 | 3,568 | 3,568 | 3,568 | 3,568 | 3,568 | 3,568 | 3,568 | 3,568 | 3,568 |
| Proxy | 0 | 0 | 0 | 2 | 3 | 6 | 6 | 6 | 6 | 6 | 6 | 107 | 258 | 258 | 258 | 258 | 258 | 258 | 258 | 258 | 258 | 258 | 258 | 258 | 258 | 258 | 258 | 258 | 258 | 258 | 258 | 258 | 258 | 258 | 258 | 258 | 258 | 258 | 258 | 259 | 259 | 259 | 259 | 259 | 259 | 259 | 259 | 259 | 259 | 259 | 296 | 310 | 310 | 310 | 310 | 310 | 310 | 310 | 310 | 310 | 310 |
| Array | 0 | 0 | 0 | 75 | 115 | 119 | 119 | 207 | 207 | 564 | 1,885 | 2,351 | 2,351 | 2,391 | 2,393 | 2,393 | 2,393 | 2,393 | 2,393 | 2,393 | 2,393 | 2,393 | 2,393 | 2,393 | 2,393 | 2,393 | 2,393 | 2,408 | 2,655 | 2,770 | 2,871 | 2,952 | 2,990 | 3,016 | 3,017 | 3,017 | 3,017 | 3,017 | 3,017 | 3,017 | 3,017 | 3,017 | 3,017 | 3,017 | 3,017 | 3,021 | 3,038 | 3,042 | 3,042 | 3,042 | 3,042 | 3,042 | 3,042 | 3,042 | 3,042 | 3,042 | 3,042 | 3,042 | 3,042 | 3,042 | 3,042 |
| Buffers and typed data | 0 | 0 | 0 | 101 | 143 | 180 | 180 | 180 | 180 | 180 | 180 | 1,115 | 1,340 | 1,409 | 1,428 | 1,428 | 1,428 | 1,428 | 1,428 | 1,428 | 1,428 | 1,428 | 1,428 | 1,428 | 1,428 | 1,428 | 1,428 | 1,428 | 1,428 | 1,428 | 1,449 | 1,449 | 1,449 | 1,449 | 1,745 | 1,950 | 2,241 | 2,575 | 2,745 | 2,903 | 2,990 | 3,005 | 3,031 | 3,045 | 3,157 | 3,395 | 3,400 | 3,400 | 3,411 | 3,411 | 3,411 | 3,411 | 3,411 | 3,411 | 3,411 | 3,411 | 3,411 | 3,411 | 3,411 | 3,411 | 3,411 |
| String | 0 | 0 | 0 | 61 | 97 | 98 | 98 | 98 | 98 | 98 | 98 | 99 | 99 | 115 | 717 | 735 | 781 | 891 | 934 | 973 | 984 | 984 | 984 | 984 | 984 | 984 | 984 | 984 | 984 | 984 | 984 | 984 | 992 | 997 | 997 | 997 | 997 | 997 | 997 | 997 | 997 | 997 | 997 | 997 | 997 | 997 | 997 | 997 | 997 | 997 | 997 | 1,104 | 1,146 | 1,162 | 1,162 | 1,162 | 1,162 | 1,162 | 1,162 | 1,162 | 1,199 |
| RegExp | 0 | 0 | 0 | 6 | 10 | 11 | 11 | 11 | 11 | 11 | 11 | 12 | 12 | 15 | 589 | 589 | 589 | 589 | 589 | 589 | 608 | 611 | 640 | 723 | 785 | 848 | 888 | 1,171 | 1,481 | 1,504 | 1,516 | 1,516 | 1,516 | 1,516 | 1,516 | 1,516 | 1,516 | 1,522 | 1,522 | 1,522 | 1,522 | 1,522 | 1,522 | 1,522 | 1,522 | 1,522 | 1,522 | 1,522 | 1,522 | 1,522 | 1,522 | 1,522 | 1,522 | 1,585 | 1,585 | 1,585 | 1,585 | 1,585 | 1,585 | 1,585 | 1,598 |
| Promise | 0 | 0 | 0 | 26 | 36 | 40 | 50 | 50 | 50 | 108 | 108 | 407 | 605 | 619 | 619 | 619 | 619 | 619 | 619 | 619 | 619 | 619 | 619 | 619 | 619 | 619 | 619 | 619 | 619 | 619 | 619 | 619 | 619 | 619 | 619 | 619 | 619 | 619 | 619 | 619 | 619 | 619 | 619 | 619 | 619 | 619 | 619 | 619 | 619 | 619 | 619 | 620 | 620 | 620 | 620 | 620 | 620 | 620 | 620 | 620 | 620 |
| Iterators | 0 | 0 | 0 | 35 | 35 | 39 | 39 | 39 | 39 | 39 | 39 | 40 | 40 | 53 | 54 | 92 | 96 | 96 | 96 | 96 | 108 | 123 | 123 | 123 | 259 | 459 | 505 | 559 | 572 | 572 | 572 | 572 | 572 | 572 | 572 | 572 | 572 | 572 | 572 | 572 | 572 | 572 | 572 | 572 | 572 | 572 | 572 | 594 | 602 | 602 | 602 | 602 | 602 | 602 | 602 | 602 | 602 | 602 | 602 | 602 | 602 |
| Map and Set families | 0 | 0 | 0 | 48 | 78 | 93 | 93 | 93 | 93 | 93 | 93 | 97 | 97 | 145 | 164 | 164 | 164 | 164 | 351 | 554 | 656 | 741 | 816 | 817 | 817 | 817 | 817 | 817 | 817 | 817 | 817 | 817 | 817 | 817 | 817 | 817 | 817 | 817 | 817 | 817 | 817 | 817 | 817 | 817 | 817 | 817 | 817 | 817 | 817 | 817 | 817 | 817 | 817 | 817 | 817 | 817 | 817 | 817 | 817 | 817 | 817 |
| Temporal | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 619 | 977 | 1,255 | 1,435 | 1,535 | 1,583 | 1,728 | 1,883 | 1,991 | 1,991 | 1,991 | 2,078 | 2,078 | 2,078 | 2,078 | 2,078 | 2,112 | 2,132 | 2,239 | 2,372 | 2,372 | 2,372 | 2,372 | 2,372 | 2,372 | 2,372 | 2,372 | 2,372 | 2,372 | 2,477 | 2,519 | 2,561 | 2,723 | 2,854 | 2,970 | 3,319 | 3,373 | 3,373 | 3,373 | 3,373 | 3,454 | 3,561 | 3,744 |
| Date | 0 | 0 | 0 | 133 | 179 | 183 | 183 | 183 | 183 | 183 | 183 | 186 | 186 | 191 | 192 | 192 | 192 | 192 | 192 | 192 | 192 | 192 | 192 | 192 | 192 | 192 | 341 | 395 | 395 | 396 | 396 | 396 | 396 | 396 | 396 | 396 | 396 | 400 | 400 | 400 | 400 | 400 | 400 | 400 | 442 | 442 | 442 | 442 | 508 | 566 | 604 | 609 | 609 | 609 | 609 | 609 | 609 | 609 | 609 | 609 | 609 |
| Number, BigInt and Math | 0 | 12 | 16 | 164 | 217 | 230 | 230 | 230 | 230 | 230 | 230 | 231 | 231 | 242 | 308 | 308 | 308 | 497 | 533 | 533 | 533 | 533 | 533 | 533 | 533 | 533 | 533 | 533 | 533 | 533 | 533 | 533 | 533 | 533 | 533 | 533 | 533 | 587 | 587 | 587 | 587 | 587 | 587 | 587 | 690 | 690 | 690 | 690 | 706 | 729 | 730 | 730 | 730 | 730 | 730 | 730 | 730 | 730 | 730 | 730 | 730 |
| Other built-ins | 0 | 5 | 5 | 38 | 53 | 101 | 103 | 103 | 103 | 103 | 105 | 281 | 281 | 308 | 432 | 432 | 551 | 560 | 560 | 560 | 560 | 560 | 560 | 560 | 605 | 605 | 605 | 605 | 605 | 609 | 655 | 822 | 841 | 841 | 895 | 1,048 | 1,071 | 1,186 | 1,186 | 1,186 | 1,190 | 1,190 | 1,190 | 1,190 | 1,260 | 1,335 | 1,449 | 1,603 | 1,626 | 1,628 | 1,707 | 1,740 | 1,797 | 1,876 | 1,876 | 1,876 | 1,876 | 1,876 | 1,876 | 1,876 | 1,876 |
| Internationalization | 0 | 0 | 0 | 7 | 7 | 7 | 7 | 7 | 7 | 7 | 7 | 7 | 7 | 7 | 7 | 7 | 7 | 7 | 7 | 7 | 7 | 7 | 7 | 7 | 7 | 7 | 7 | 7 | 205 | 420 | 486 | 486 | 486 | 486 | 486 | 486 | 486 | 486 | 486 | 486 | 546 | 654 | 706 | 796 | 1,254 | 1,710 | 1,752 | 1,774 | 1,774 | 1,774 | 1,774 | 1,774 | 1,827 | 2,158 | 2,233 | 2,314 | 2,339 | 2,484 | 2,634 | 2,683 | 2,794 |
| Annex B | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 383 | 476 | 476 | 514 | 516 | 516 | 516 | 516 | 516 | 772 | 793 | 793 | 820 | 828 | 828 | 828 | 828 | 828 | 828 | 930 | 930 | 930 | 930 | 930 | 930 | 961 | 961 | 961 | 961 | 961 | 961 | 961 | 990 |
| Staging and harness | 0 | 4 | 4 | 4 | 4 | 4 | 4 | 4 | 4 | 7 | 11 | 20 | 21 | 21 | 21 | 21 | 21 | 21 | 21 | 21 | 21 | 21 | 21 | 21 | 21 | 21 | 21 | 21 | 21 | 21 | 21 | 23 | 23 | 23 | 23 | 23 | 23 | 64 | 148 | 186 | 201 | 204 | 207 | 207 | 207 | 207 | 207 | 207 | 207 | 207 | 207 | 207 | 207 | 241 | 256 | 301 | 397 | 458 | 541 | 576 | 641 |
| **All areas** | 0 | 53 | 393 | 1,544 | 1,925 | 4,487 | 5,650 | 7,187 | 13,561 | 15,514 | 20,249 | 24,728 | 25,840 | 26,421 | 29,617 | 30,380 | 30,770 | 31,460 | 32,444 | 33,122 | 33,592 | 33,910 | 34,131 | 34,308 | 34,746 | 35,217 | 35,614 | 36,055 | 37,380 | 38,095 | 38,508 | 38,915 | 39,038 | 39,133 | 39,815 | 40,386 | 41,176 | 42,596 | 43,107 | 43,323 | 43,517 | 43,651 | 43,732 | 43,836 | 44,621 | 45,410 | 45,620 | 46,065 | 46,275 | 46,480 | 46,797 | 47,189 | 47,493 | 48,652 | 48,839 | 48,968 | 49,089 | 49,295 | 49,609 | 49,800 | 50,238 |

- #0 Before Test262
- #1 Primitives and syntax errors
- #2 Assignment targets and decimals
- #3 Methods and early errors
- #4 Constructors and string escapes
- #5 Classes and early errors
- #6 Promises and object effects
- #7 Module resolution and async iteration
- #8 Binding patterns and error coverage
- #9 Assignment targets and Promise methods
- #10 Generators and array callbacks
- #11 Live modules and async control flow
- #12 Async module graphs and intrinsic properties
- #13 Dynamic imports and Promise diagnostics
- #14 Super + RegExp + numeric literals
- #15 Binary + iterator + class semantics
- #16 Unicode and async functions
- #17 String calls and deferred evaluation
- #18 Temporal metadata and statement completions
- #19 Temporal receivers and collection iteration
- #20 ISO errors and live Set operations
- #21 ISO strings and asynchronous iteration
- #22 Native Map insertion and regular expressions
- #23 Temporal argument order and RegExp captures
- #24 Iterator helpers and calendar identifiers
- #25 Iterator reentry and calendar fields
- #26 Date arguments and rounded differences
- #27 Date effects and RegExp context
- #28 Linked calls and ISO dates
- #29 Host clocks and prototype properties
- #30 eval RegExp and array effects 38508
- #31 38915 including resource disposal and eval
- #32 39038 including Promise queue proofs
- #33 39133 including generator return proofs
- #34 39815 including typed callback proofs
- #35 40386 plus audited species arity splits
- #36 41176 and direct eval scope
- #37 42596 files and deferred module cycles
- #38 43107 files and typed module dependencies
- #39 43323 files and module disposal
- #40 43517 files with smaller parser
- #41 43651 files with all IsHTMLDDA cases
- #42 43732 files with calendar chaining
- #43 43836 files with month boundaries
- #44 44621 files and calendar balancing
- #45 45410 files and dated proof history
- #46 45620 files and immutable byte writes
- #47 46065 files and composition across calls
- #48 46275 files with duration conversions
- #49 46480 files and ASI completion values
- #50 46797 files and temporal rounding
- #51 47189 files and resource disposal
- #52 47493 files and fixed-offset conversions
- #53 48652 files and pinned diagnostic totals
- #54 48839 files and calendar field checks
- #55 48968 files and resource disposal checks
- #56 49089 files and property helper checks
- #57 49295 files and all harness Scripts
- #58 49609 files and 95458 modes
- #59 49800 files and 95834 modes
- #60 50238 files and 96701 modes

## How files are grouped

Each [pinned file](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test) appears once. The [classification rules](../../scripts/proof-trends.mjs) use Test262 metadata and paths. A file may exercise several features. Its group describes its test directory.

- Expected errors include parse, module resolution and runtime errors from every directory.
- Within positive language tests, destructuring directories take priority over classes, functions, statements and expressions. Modules and imports cover the module-code, import and export directories.
- Built-in groups use the top-level object directory. Buffers and typed data include Atomics and DataView. Internationalization includes its own Temporal tests.
- A file counts only when its source and all required modes match the pinned inventory and the proof report matches the [milestone digest](../../test262/history.json).

## Reproduction

Run `node scripts/proof-trends.mjs` to verify the committed chart and tables offline. A [full replay](../../test262/README.md) recomputes the latest point against the pinned corpus. Recording a new milestone extends this series. Use `node scripts/proof-trends.mjs --record artifacts/test262/proofs.json` to add a missing last point from its saved report, or supply reports in milestone order with `--rebuild` to recreate the series.
