| id | control | expected | python | C | result | python reason | C reason |
|---|---|---|---|---|---|---|---|
| C01 | original certificate, correct SHA-256 | ACCEPT | ACCEPT | ACCEPT | ok |  |  |
| C02 | original certificate, corrupted expected SHA-256 | REJECT | REJECT | REJECT | ok | SHA-256 mismatch: expected d6cad1be8a0d898be77a51ea0e27267770ab8f34f7db8f88702349dbaf4dd7a0, got d6cad1be8a0d8 | SHA-256 mismatch: expected d6cad1be8a0d898be77a51ea0e27267770ab8f34f7db8f88702349dbaf4dd7a0, got d6cad1be8a0d8 |
| C03 | tampered bound 1451305475292588/10^15 | REJECT | REJECT | REJECT | ok | score is not strictly below the bound 1451305475292588/1000000000000000 | score is not strictly below the bound 1451305475292588/1000000000000000 |
| C04 | JSON claim tampered to 1.451305475292588 | REJECT | REJECT | REJECT | ok | declared claim 1.451305475292588 is below the exact score | declared claim 1.451305475292588 is below the exact score |
| C05 | height v[122056] +1, metadata unchanged | REJECT | REJECT | REJECT | ok | declared sum_v=293206822196766257848 != computed 293206822196766257849; declared score_num=1949516888592680059 | declared sum_v=293206822196766257848 != computed; declared score_num=1949516888592680059852669907037867980800  |
| C06 | height v[0] -1, metadata unchanged | REJECT | REJECT | REJECT | ok | declared sum_v=293206822196766257848 != computed 293206822196766257847; declared score_num=1949516888592680059 | declared sum_v=293206822196766257848 != computed; declared score_num=1949516888592680059852669907037867980800  |
| C07 | zero sum (v=[3,-1,-2]) | REJECT | REJECT | REJECT | ok | sum of heights is zero: int f = 0, ratio undefined | sum of heights is zero: int f = 0, ratio undefined |
| C08 | all-zero heights (n=4) | REJECT | REJECT | REJECT | ok | sum of heights is zero: int f = 0, ratio undefined | sum of heights is zero: int f = 0, ratio undefined |
| C09 | wrong length: last entry dropped, n=819200 | REJECT | REJECT | REJECT | ok | length mismatch: declared n=819200 but len(v_int)=819199 | length mismatch: declared n=819200 but len(v_int)=819199 |
| C10 | wrong length: extra 0 appended, n=819200 | REJECT | REJECT | REJECT | ok | length mismatch: declared n=819200 but len(v_int)=819201 | length mismatch: declared n=819200 but len(v_int)=819201 |
| C11 | declared n = 819201 | REJECT | REJECT | REJECT | ok | length mismatch: declared n=819201 but len(v_int)=819200 | length mismatch: declared n=819201 but len(v_int)=819200 |
| C12 | v[5] replaced by its float64 value | REJECT | REJECT | REJECT | ok | v_int[5] is not an integer (got float: 3.990402913943305e+16) | v_int[5] is not an integer (got float: 3.990402913943305e+16) |
| C13 | integer-valued float token 12345.0 | REJECT | REJECT | REJECT | ok | v_int[1] is not an integer (got float: 12345.0) | v_int[1] is not an integer (got float: 12345.0) |
| C14 | string entry "123" | REJECT | REJECT | REJECT | ok | v_int[1] is not an integer (got str: '123') | v_int[1] is not an integer (got string) |
| C15 | boolean entry true | REJECT | REJECT | REJECT | ok | v_int[1] is not an integer (got bool: True) | v_int[1] is not an integer (got bool) |
| C16 | null entry | REJECT | REJECT | REJECT | ok | v_int[1] is not an integer (got NoneType: None) | v_int[1] is not an integer (got null) |
| C17 | exponent token 1e3 | REJECT | REJECT | REJECT | ok | v_int[1] is not an integer (got float: 1000.0) | v_int[1] is not an integer (got float: 1e3) |
| C18 | truncated gzip payload (first half) | REJECT | REJECT | REJECT | ok | gzip decode failed: EOFError: Compressed file ended before the end-of-stream marker was reached | gzip decode failed: truncated stream (no end-of-stream marker) |
| C19 | gzip trailer (CRC32+ISIZE) removed | REJECT | REJECT | REJECT | ok | gzip decode failed: EOFError: Compressed file ended before the end-of-stream marker was reached | gzip decode failed: truncated stream (no end-of-stream marker) |
| C20 | one byte flipped mid-stream | REJECT | REJECT | REJECT | ok | gzip decode failed: BadGzipFile: CRC check failed 0x21c94904 != 0xd54e0116 | gzip decode failed: zlib rc=-3 (incorrect data check) |
| C21 | sign-flipped vector, stale metadata | REJECT | REJECT | REJECT | ok | declared sum_v=293206822196766257848 != computed -293206822196766257848 | declared sum_v=293206822196766257848 != computed |
| C22 | sign-flipped vector, consistent metadata (C(-f)=C(f): valid) | ACCEPT | ACCEPT | ACCEPT | ok |  |  |
| C23 | v[244112] += 1000000000000 toward the deciding knot, metadata stripped | REJECT | REJECT | REJECT | ok | score is not strictly below the bound 1451305475292589/1000000000000000 | score is not strictly below the bound 1451305475292589/1000000000000000 |
| C24 | original heights, metadata stripped (only n, v_int) | ACCEPT | ACCEPT | ACCEPT | ok |  |  |
| C25 | tiny v=[1], bound 2000000001/10^9 | ACCEPT | ACCEPT | ACCEPT | ok |  |  |
| C26 | tiny v=[1], bound exactly 2/1 (strict inequality) | REJECT | REJECT | REJECT | ok | score is not strictly below the bound 2/1 | score is not strictly below the bound 2/1 |
| C27 | duplicate key n | REJECT | REJECT | REJECT | ok | duplicate JSON key 'n' | duplicate JSON key 'n' |
| C28 | declared score_num + 1 | REJECT | REJECT | REJECT | ok | declared score_num=1949516888592680059852669907037867980801 != computed 19495168885926800598526699070378679808 | declared score_num=1949516888592680059852669907037867980801 != computed |
| C29 | declared max_abs_v - 1 | REJECT | REJECT | REJECT | ok | declared max_abs_v=72057594037927927 != computed 72057594037927928 | declared max_abs_v=72057594037927927 != computed |
| R00a | random N=15 |v|<=9: bound = brute+1e-30 | ACCEPT | ACCEPT | ACCEPT | ok |  |  |
| R00b | random N=15: bound = brute score exactly | REJECT | REJECT | REJECT | ok | score is not strictly below the bound 2320/3 | score is not strictly below the bound 2320/3 |
| R01a | random N=23 |v|<=9: bound = brute+1e-30 | ACCEPT | ACCEPT | ACCEPT | ok |  |  |
| R01b | random N=23: bound = brute score exactly | REJECT | REJECT | REJECT | ok | score is not strictly below the bound 5589/32 | score is not strictly below the bound 5589/32 |
| R02a | random N=17 |v|<=1099511627776: bound = brute+1e-30 | ACCEPT | ACCEPT | ACCEPT | ok |  |  |
| R02b | random N=17: bound = brute score exactly | REJECT | REJECT | REJECT | ok | score is not strictly below the bound 143704700743348081282256140/2382747558643822179353041 | score is not strictly below the bound 143704700743348081282256140/2382747558643822179353041 |
| R03a | random N=24 |v|<=9: bound = brute+1e-30 | ACCEPT | ACCEPT | ACCEPT | ok |  |  |
| R03b | random N=24: bound = brute score exactly | REJECT | REJECT | REJECT | ok | score is not strictly below the bound 19680/1369 | score is not strictly below the bound 19680/1369 |
| R04a | random N=12 |v|<=2305843009213693952: bound = brute+1e-30 | ACCEPT | ACCEPT | ACCEPT | ok |  |  |
| R04b | random N=12: bound = brute score exactly | REJECT | REJECT | REJECT | ok | score is not strictly below the bound 203134914470024622467360263484952666224/15189212431161174835493624406101 | score is not strictly below the bound 203134914470024622467360263484952666224/15189212431161174835493624406101 |
| R05a | random N=17 |v|<=2305843009213693952: bound = brute+1e-30 | ACCEPT | ACCEPT | ACCEPT | ok |  |  |
| R05b | random N=17: bound = brute score exactly | REJECT | REJECT | REJECT | ok | score is not strictly below the bound 35762489192429504269270073145771120211/792325446196234534732556871615905 | score is not strictly below the bound 35762489192429504269270073145771120211/792325446196234534732556871615905 |
| R06a | random N=6 |v|<=1099511627776: bound = brute+1e-30 | ACCEPT | ACCEPT | ACCEPT | ok |  |  |
| R06b | random N=6: bound = brute score exactly | REJECT | REJECT | REJECT | ok | score is not strictly below the bound 13839217844678199215200800/488143566090802043848969 | score is not strictly below the bound 13839217844678199215200800/488143566090802043848969 |
| R07a | random N=21 |v|<=1000000: bound = brute+1e-30 | ACCEPT | ACCEPT | ACCEPT | ok |  |  |
| R07b | random N=21: bound = brute score exactly | REJECT | REJECT | REJECT | ok | score is not strictly below the bound 174822427611972/2189077079809 | score is not strictly below the bound 174822427611972/2189077079809 |
| R08a | random N=1 |v|<=2305843009213693952: bound = brute+1e-30 | ACCEPT | ACCEPT | ACCEPT | ok |  |  |
| R08b | random N=1: bound = brute score exactly | REJECT | REJECT | REJECT | ok | score is not strictly below the bound 2/1 | score is not strictly below the bound 2/1 |
| R09a | random N=11 |v|<=9: bound = brute+1e-30 | ACCEPT | ACCEPT | ACCEPT | ok |  |  |
| R09b | random N=11: bound = brute score exactly | REJECT | REJECT | REJECT | ok | score is not strictly below the bound 4752/1 | score is not strictly below the bound 4752/1 |
| R10a | random N=16 |v|<=1099511627776: bound = brute+1e-30 | ACCEPT | ACCEPT | ACCEPT | ok |  |  |
| R10b | random N=16: bound = brute score exactly | REJECT | REJECT | REJECT | ok | score is not strictly below the bound 2180575061806419941506288/102454827786420694326075 | score is not strictly below the bound 2180575061806419941506288/102454827786420694326075 |
| R11a | random N=8 |v|<=9: bound = brute+1e-30 | ACCEPT | ACCEPT | ACCEPT | ok |  |  |
| R11b | random N=8: bound = brute score exactly | REJECT | REJECT | REJECT | ok | score is not strictly below the bound 4336/1089 | score is not strictly below the bound 4336/1089 |
| R12a | random N=13 |v|<=1000000: bound = brute+1e-30 | ACCEPT | ACCEPT | ACCEPT | ok |  |  |
| R12b | random N=13: bound = brute score exactly | REJECT | REJECT | REJECT | ok | score is not strictly below the bound 41615065570403/5785801855218 | score is not strictly below the bound 41615065570403/5785801855218 |
| R13a | random N=12 |v|<=2305843009213693952: bound = brute+1e-30 | ACCEPT | ACCEPT | ACCEPT | ok |  |  |
| R13b | random N=12: bound = brute score exactly | REJECT | REJECT | REJECT | ok | score is not strictly below the bound 282903214213522170587248453080597502704/39668956422200865896893132005087 | score is not strictly below the bound 282903214213522170587248453080597502704/39668956422200865896893132005087 |
| R14a | random N=23 |v|<=1099511627776: bound = brute+1e-30 | ACCEPT | ACCEPT | ACCEPT | ok |  |  |
| R14b | random N=23: bound = brute score exactly | REJECT | REJECT | REJECT | ok | score is not strictly below the bound 283876159641176964000509764/6325719817602633878021449 | score is not strictly below the bound 283876159641176964000509764/6325719817602633878021449 |
| R15a | random N=4 |v|<=1099511627776: bound = brute+1e-30 | ACCEPT | ACCEPT | ACCEPT | ok |  |  |
| R15b | random N=4: bound = brute score exactly | REJECT | REJECT | REJECT | ok | score is not strictly below the bound 660622493663479627136504/239559931510757207543767 | score is not strictly below the bound 660622493663479627136504/239559931510757207543767 |
| R16a | random N=3 |v|<=1099511627776: bound = brute+1e-30 | ACCEPT | ACCEPT | ACCEPT | ok |  |  |
| R16b | random N=3: bound = brute score exactly | REJECT | REJECT | REJECT | ok | score is not strictly below the bound 1174943256392984725920600/224931757198396622654281 | score is not strictly below the bound 1174943256392984725920600/224931757198396622654281 |
| R17a | random N=20 |v|<=9: bound = brute+1e-30 | ACCEPT | ACCEPT | ACCEPT | ok |  |  |
| R17b | random N=20: bound = brute score exactly | REJECT | REJECT | REJECT | ok | score is not strictly below the bound 13840/289 | score is not strictly below the bound 13840/289 |
| R18a | random N=14 |v|<=1099511627776: bound = brute+1e-30 | ACCEPT | ACCEPT | ACCEPT | ok |  |  |
| R18b | random N=14: bound = brute score exactly | REJECT | REJECT | REJECT | ok | score is not strictly below the bound 22237608245085696592170272/678146406747841519656843 | score is not strictly below the bound 22237608245085696592170272/678146406747841519656843 |
| R19a | random N=15 |v|<=2305843009213693952: bound = brute+1e-30 | ACCEPT | ACCEPT | ACCEPT | ok |  |  |
| R19b | random N=15: bound = brute score exactly | REJECT | REJECT | REJECT | ok | score is not strictly below the bound 13933173390160731648841965042931250915/126374047885351556814933279878532 | score is not strictly below the bound 13933173390160731648841965042931250915/126374047885351556814933279878532 |
| R20a | random N=23 |v|<=9: bound = brute+1e-30 | ACCEPT | ACCEPT | ACCEPT | ok |  |  |
| R20b | random N=23: bound = brute score exactly | REJECT | REJECT | REJECT | ok | score is not strictly below the bound 4531/24 | score is not strictly below the bound 4531/24 |
| R21a | random N=12 |v|<=1099511627776: bound = brute+1e-30 | ACCEPT | ACCEPT | ACCEPT | ok |  |  |
| R21b | random N=12: bound = brute score exactly | REJECT | REJECT | REJECT | ok | score is not strictly below the bound 120629147455879363010815776/5171724645107258980761889 | score is not strictly below the bound 120629147455879363010815776/5171724645107258980761889 |
| R22a | random N=12 |v|<=2305843009213693952: bound = brute+1e-30 | ACCEPT | ACCEPT | ACCEPT | ok |  |  |
| R22b | random N=12: bound = brute score exactly | REJECT | REJECT | REJECT | ok | score is not strictly below the bound 50563251808892672181009582459919108352/609474967279973369641827286616579 | score is not strictly below the bound 50563251808892672181009582459919108352/609474967279973369641827286616579 |
| R23a | random N=2 |v|<=1000000: bound = brute+1e-30 | ACCEPT | ACCEPT | ACCEPT | ok |  |  |
| R23b | random N=2: bound = brute score exactly | REJECT | REJECT | REJECT | ok | score is not strictly below the bound 2656924650592/5666626729 | score is not strictly below the bound 2656924650592/5666626729 |
