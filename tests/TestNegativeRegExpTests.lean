import TestNegativeRegExp
set_option backward.match.sparseCases false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
namespace JsProof.Test262.Negative.RegExp
#print axioms JsProof.Test262.Negative.RegExp.check
#print axioms JsProof.Test262.Negative.RegExp.unique_iff
#print axioms JsProof.Test262.Negative.Header.source_suffix
#print axioms JsProof.Test262.Negative.RegExp.sound
#print axioms JsProof.Test262.Negative.RegExp.rejects_sound
#print axioms JsProof.Test262.Negative.RegExp.both
#print axioms JsProof.Test262.Negative.RegExp.rejects_both
#print axioms JsProof.Test262.Negative.RegExp.SyntaxError.excludes
example : check false "/abc/ig;" = none := by rfl
example : check true "/abc/ig;" = none := by rfl
example : check false "/abc/dgimsuy;" = none := by rfl
example : check true "/abc/dgimsuy;" = none := by rfl
example : check false "/x/v;" = none := by rfl
example : check true "/x/v;" = none := by rfl
example : check false "/(?:a)/;" = none := by rfl
example : check true "/(?:a)/;" = none := by rfl
example : check false "/(?i:a)/;" = none := by rfl
example : check true "/(?i:a)/;" = none := by rfl
example : check false "/(?im-s:a)/;" = none := by rfl
example : check true "/(?im-s:a)/;" = none := by rfl
example : check false "/(?i-:a)/;" = none := by rfl
example : check true "/(?i-:a)/;" = none := by rfl
example : check false "/(?-m:a)/;" = none := by rfl
example : check true "/(?-m:a)/;" = none := by rfl
example : check false "/(?=a)?/;" = none := by rfl
example : check true "/(?=a)?/;" = none := by rfl
example : check false "/.(?=.)?/;" = none := by rfl
example : check true "/.(?=.)?/;" = none := by rfl
example : check false "/(?<=a)b/u;" = none := by rfl
example : check true "/(?<=a)b/u;" = none := by rfl
example : check false "/(?<!.)a/;" = none := by rfl
example : check true "/(?<!.)a/;" = none := by rfl
example : check false "/a{2,3}/;" = none := by rfl
example : check true "/a{2,3}/;" = none := by rfl
example : check false "/a{2,}/;" = none := by rfl
example : check true "/a{2,}/;" = none := by rfl
example : check false "/a{2}/;" = none := by rfl
example : check true "/a{2}/;" = none := by rfl
example : check false "/a{0,0}/;" = none := by rfl
example : check true "/a{0,0}/;" = none := by rfl
example : check false "/{/;" = none := by rfl
example : check true "/{/;" = none := by rfl
example : check false "/\\c0/;" = none := by rfl
example : check true "/\\c0/;" = none := by rfl
example : check false "/\\M/;" = none := by rfl
example : check true "/\\M/;" = none := by rfl
example : check false "/\\1/;" = none := by rfl
example : check true "/\\1/;" = none := by rfl
example : check false "/\\8/;" = none := by rfl
example : check true "/\\8/;" = none := by rfl
example : check false "/[\\d-a]/;" = none := by rfl
example : check true "/[\\d-a]/;" = none := by rfl
example : check false "/[--\\d]/;" = none := by rfl
example : check true "/[--\\d]/;" = none := by rfl
example : check false "/[\\s-\\d]/;" = none := by rfl
example : check true "/[\\s-\\d]/;" = none := by rfl
example : check false "/[a-z]/u;" = none := by rfl
example : check true "/[a-z]/u;" = none := by rfl
example : check false "/(?<a>a)\\k<a>/u;" = none := by rfl
example : check true "/(?<a>a)\\k<a>/u;" = none := by rfl
example : check false "/\\k<a>(?<a>.)/u;" = none := by rfl
example : check true "/\\k<a>(?<a>.)/u;" = none := by rfl
example : check false "/\\k<a>/;" = none := by rfl
example : check true "/\\k<a>/;" = none := by rfl
example : check false "/\\k/;" = none := by rfl
example : check true "/\\k/;" = none := by rfl
example : check false "/(?<a>x)|(?<a>y)/u;" = none := by rfl
example : check true "/(?<a>x)|(?<a>y)/u;" = none := by rfl
example : check false "/(?<a>x)|(?<a>y)\\k<a>/u;" = none := by rfl
example : check true "/(?<a>x)|(?<a>y)\\k<a>/u;" = none := by rfl
example : check false "/(?<\\u0061>x)\\k<a>/u;" = none := by rfl
example : check true "/(?<\\u0061>x)\\k<a>/u;" = none := by rfl
example : check false "/(?<a>.)\\k<\\u0061>/u;" = none := by rfl
example : check true "/(?<a>.)\\k<\\u0061>/u;" = none := by rfl
example : check false "/(?<\\uD801\\uDC00>a)/u;" = none := by rfl
example : check true "/(?<\\uD801\\uDC00>a)/u;" = none := by rfl
example : check false "/(?<𐐀>a)/u;" = none := by rfl
example : check true "/(?<𐐀>a)/u;" = none := by rfl
example : check false "/(?<x\\u200C>a)/u;" = none := by rfl
example : check true "/(?<x\\u200C>a)/u;" = none := by rfl
example : check false "/(?<a𐒤>a)/u;" = none := by rfl
example : check true "/(?<a𐒤>a)/u;" = none := by rfl
example : check false "/(?<a\\uD801\\uDCA4>a)/u;" = none := by rfl
example : check true "/(?<a\\uD801\\uDCA4>a)/u;" = none := by rfl
example : check false "/(?<a\\u{104A4}>a)/u;" = none := by rfl
example : check true "/(?<a\\u{104A4}>a)/u;" = none := by rfl
example : check false "/(?<a𐒤>a)/;" = none := by rfl
example : check true "/(?<a𐒤>a)/;" = none := by rfl
example : check false "/(?<a٣>a)/u;" = none := by rfl
example : check true "/(?<a٣>a)/u;" = none := by rfl
example : check false "/(?<é>x)/u;" = none := by rfl
example : check true "/(?<é>x)/u;" = none := by rfl
example : check false "/(?<a𐐀>x)/u;" = none := by rfl
example : check true "/(?<a𐐀>x)/u;" = none := by rfl
example : check false "/(?<aπ>x)/u;" = none := by rfl
example : check true "/(?<aπ>x)/u;" = none := by rfl
example : check false "/(?<a$>a)\\k<a$>/;" = none := by rfl
example : check true "/(?<a$>a)\\k<a$>/;" = none := by rfl
example : check false "/(?<=a>.)/;" = none := by rfl
example : check true "/(?<=a>.)/;" = none := by rfl
example : check false "/(?<!a>.)/;" = none := by rfl
example : check true "/(?<!a>.)/;" = none := by rfl
example : check false "/[a/b]/;" = none := by rfl
example : check true "/[a/b]/;" = none := by rfl
example : check false "/\\//;" = none := by rfl
example : check true "/\\//;" = none := by rfl
example : check false "/a\\/b/;" = none := by rfl
example : check true "/a\\/b/;" = none := by rfl
example : check false "/\\u{10FFFF}/u;" = none := by rfl
example : check true "/\\u{10FFFF}/u;" = none := by rfl
example : check false "/\\u{D800}/u;" = none := by rfl
example : check true "/\\u{D800}/u;" = none := by rfl
example : check false "/\\u{1,}/;" = none := by rfl
example : check true "/\\u{1,}/;" = none := by rfl
example : check false "/\\u{1F_639}/;" = none := by rfl
example : check true "/\\u{1F_639}/;" = none := by rfl
example : check false "/\\u{110000}/;" = none := by rfl
example : check true "/\\u{110000}/;" = none := by rfl
example : check false "/(?:)/;" = none := by rfl
example : check true "/(?:)/;" = none := by rfl
example : check false "/x/ / y;" = none := by rfl
example : check true "/x/ / y;" = none := by rfl
example : check false "var a=/x/;" = none := by rfl
example : check true "var a=/x/;" = none := by rfl
example : check false "x / y / z;" = none := by rfl
example : check true "x / y / z;" = none := by rfl
example : check false "/* /(?i-i:a)/ */ /x/;" = none := by rfl
example : check true "/* /(?i-i:a)/ */ /x/;" = none := by rfl
example : check false "// /(?i-i:a)/\n/x/;" = none := by rfl
example : check true "// /(?i-i:a)/\n/x/;" = none := by rfl
example : check false "// line /x/;" = none := by rfl
example : check true "// line /x/;" = none := by rfl
example : check false "/* unicode ∉ */ /[a-z]/u;" = none := by rfl
example : check true "/* unicode ∉ */ /[a-z]/u;" = none := by rfl
example : check false "///" = none := by rfl
example : check true "///" = none := by rfl
example : check false "/* comment */" = none := by rfl
example : check true "/* comment */" = none := by rfl
example : check false "1 / 2;" = none := by rfl
example : check true "1 / 2;" = none := by rfl
example : check false "tag`/invalid/gg`;" = none := by rfl
example : check true "tag`/invalid/gg`;" = none := by rfl
example : SyntaxError false "/x/G;" := rejects_sound (by rfl)
example : SyntaxError true "/x/G;" := rejects_sound (by rfl)
example : SyntaxError false "/x/gg;" := rejects_sound (by rfl)
example : SyntaxError true "/x/gg;" := rejects_sound (by rfl)
example : SyntaxError false "/x/uv;" := rejects_sound (by rfl)
example : SyntaxError true "/x/uv;" := rejects_sound (by rfl)
example : SyntaxError false "/x/vu;" := rejects_sound (by rfl)
example : SyntaxError true "/x/vu;" := rejects_sound (by rfl)
example : SyntaxError false "/x/\\u0067;" := rejects_sound (by rfl)
example : SyntaxError true "/x/\\u0067;" := rejects_sound (by rfl)
example : SyntaxError false "/(?i-i:a)/;" := rejects_sound (by rfl)
example : SyntaxError true "/(?i-i:a)/;" := rejects_sound (by rfl)
example : SyntaxError false "/(?m-im:a)/;" := rejects_sound (by rfl)
example : SyntaxError true "/(?m-im:a)/;" := rejects_sound (by rfl)
example : SyntaxError false "/(?-:a)/;" := rejects_sound (by rfl)
example : SyntaxError true "/(?-:a)/;" := rejects_sound (by rfl)
example : SyntaxError false "/(?i)/;" := rejects_sound (by rfl)
example : SyntaxError true "/(?i)/;" := rejects_sound (by rfl)
example : SyntaxError false "/(?-g:a)/;" := rejects_sound (by rfl)
example : SyntaxError true "/(?-g:a)/;" := rejects_sound (by rfl)
example : SyntaxError false "/(?s\u0000:a)/;" := rejects_sound (by rfl)
example : SyntaxError true "/(?s\u0000:a)/;" := rejects_sound (by rfl)
example : SyntaxError false "/(?\\u0069:a)/u;" := rejects_sound (by rfl)
example : SyntaxError true "/(?\\u0069:a)/u;" := rejects_sound (by rfl)
example : SyntaxError false "/(?iͥ:a)/;" := rejects_sound (by rfl)
example : SyntaxError true "/(?iͥ:a)/;" := rejects_sound (by rfl)
example : SyntaxError false "/(?ſ:a)/;" := rejects_sound (by rfl)
example : SyntaxError true "/(?ſ:a)/;" := rejects_sound (by rfl)
example : SyntaxError false "/(?<x>a)(?<x>b)/;" := rejects_sound (by rfl)
example : SyntaxError true "/(?<x>a)(?<x>b)/;" := rejects_sound (by rfl)
example : SyntaxError false "/(?<a>.)\\k<b>/u;" := rejects_sound (by rfl)
example : SyntaxError true "/(?<a>.)\\k<b>/u;" := rejects_sound (by rfl)
example : SyntaxError false "/\\k<a>(?<b>b)/;" := rejects_sound (by rfl)
example : SyntaxError true "/\\k<a>(?<b>b)/;" := rejects_sound (by rfl)
example : SyntaxError false "/\\k<a>/u;" := rejects_sound (by rfl)
example : SyntaxError true "/\\k<a>/u;" := rejects_sound (by rfl)
example : SyntaxError false "/\\k/u;" := rejects_sound (by rfl)
example : SyntaxError true "/\\k/u;" := rejects_sound (by rfl)
example : SyntaxError false "/\\k<>(?<a>x)/;" := rejects_sound (by rfl)
example : SyntaxError true "/\\k<>(?<a>x)/;" := rejects_sound (by rfl)
example : SyntaxError false "/(?<>a)/u;" := rejects_sound (by rfl)
example : SyntaxError true "/(?<>a)/u;" := rejects_sound (by rfl)
example : SyntaxError false "/(?<:a>a)/;" := rejects_sound (by rfl)
example : SyntaxError true "/(?<:a>a)/;" := rejects_sound (by rfl)
example : SyntaxError false "/(?<3a>a)/;" := rejects_sound (by rfl)
example : SyntaxError true "/(?<3a>a)/;" := rejects_sound (by rfl)
example : SyntaxError false "/(?<𐒤>a)/u;" := rejects_sound (by rfl)
example : SyntaxError true "/(?<𐒤>a)/u;" := rejects_sound (by rfl)
example : SyntaxError false "/(?<\\uD801\\uDCA4>a)/;" := rejects_sound (by rfl)
example : SyntaxError true "/(?<\\uD801\\uDCA4>a)/;" := rejects_sound (by rfl)
example : SyntaxError false "/(?<\\u{104A4}>a)/u;" := rejects_sound (by rfl)
example : SyntaxError true "/(?<\\u{104A4}>a)/u;" := rejects_sound (by rfl)
example : SyntaxError false "/(?<a\\uD801>.)/u;" := rejects_sound (by rfl)
example : SyntaxError true "/(?<a\\uD801>.)/u;" := rejects_sound (by rfl)
example : SyntaxError false "/(?<a\\uD83D\\uDF12>.)/;" := rejects_sound (by rfl)
example : SyntaxError true "/(?<a\\uD83D\\uDF12>.)/;" := rejects_sound (by rfl)
example : SyntaxError false "/(?<❤>a)/u;" := rejects_sound (by rfl)
example : SyntaxError true "/(?<❤>a)/u;" := rejects_sound (by rfl)
example : SyntaxError false "/(?<a\\u{110000}>.)/u;" := rejects_sound (by rfl)
example : SyntaxError true "/(?<a\\u{110000}>.)/u;" := rejects_sound (by rfl)
example : SyntaxError false "/(?<a>\\a)/u;" := rejects_sound (by rfl)
example : SyntaxError true "/(?<a>\\a)/u;" := rejects_sound (by rfl)
example : SyntaxError false "/\\M/u;" := rejects_sound (by rfl)
example : SyntaxError true "/\\M/u;" := rejects_sound (by rfl)
example : SyntaxError false "/\\8/u;" := rejects_sound (by rfl)
example : SyntaxError true "/\\8/u;" := rejects_sound (by rfl)
example : SyntaxError false "/[\\d-a]/u;" := rejects_sound (by rfl)
example : SyntaxError true "/[\\d-a]/u;" := rejects_sound (by rfl)
example : SyntaxError false "/[--\\d]/u;" := rejects_sound (by rfl)
example : SyntaxError true "/[--\\d]/u;" := rejects_sound (by rfl)
example : SyntaxError false "/.(?<=.)?/;" := rejects_sound (by rfl)
example : SyntaxError true "/.(?<=.)?/;" := rejects_sound (by rfl)
example : SyntaxError false "/.(?=.)?/u;" := rejects_sound (by rfl)
example : SyntaxError true "/.(?=.)?/u;" := rejects_sound (by rfl)
example : SyntaxError false "/.(?<!.){1,3}/;" := rejects_sound (by rfl)
example : SyntaxError true "/.(?<!.){1,3}/;" := rejects_sound (by rfl)
example : SyntaxError false "/a{10,9}/;" := rejects_sound (by rfl)
example : SyntaxError true "/a{10,9}/;" := rejects_sound (by rfl)
example : SyntaxError false "/{2}/;" := rejects_sound (by rfl)
example : SyntaxError true "/{2}/;" := rejects_sound (by rfl)
example : SyntaxError false "/?/;" := rejects_sound (by rfl)
example : SyntaxError true "/?/;" := rejects_sound (by rfl)
example : SyntaxError false "/\\u{110000}/u;" := rejects_sound (by rfl)
example : SyntaxError true "/\\u{110000}/u;" := rejects_sound (by rfl)
example : SyntaxError false "/\\u{1_2}/u;" := rejects_sound (by rfl)
example : SyntaxError true "/\\u{1_2}/u;" := rejects_sound (by rfl)
example : SyntaxError false "/a\n/;" := rejects_sound (by rfl)
example : SyntaxError true "/a\n/;" := rejects_sound (by rfl)
example : SyntaxError false "/a\r\n/;" := rejects_sound (by rfl)
example : SyntaxError true "/a\r\n/;" := rejects_sound (by rfl)
example : SyntaxError false "/a\\ /;" := rejects_sound (by rfl)
example : SyntaxError true "/a\\ /;" := rejects_sound (by rfl)
example : SyntaxError false "/a\\ /;" := rejects_sound (by rfl)
example : SyntaxError true "/a\\ /;" := rejects_sound (by rfl)
example : SyntaxError false "/a\\/" := rejects_sound (by rfl)
example : SyntaxError true "/a\\/" := rejects_sound (by rfl)
example : SyntaxError false "/*/" := rejects_sound (by rfl)
example : SyntaxError true "/*/" := rejects_sound (by rfl)
example : SyntaxError false "///\n.source;" := rejects_sound (by rfl)
example : SyntaxError true "///\n.source;" := rejects_sound (by rfl)
example : SyntaxError false "/a//.source;" := rejects_sound (by rfl)
example : SyntaxError true "/a//.source;" := rejects_sound (by rfl)
example : check false "x + /x/gg;" = none := by rfl
example : check false "/x/g; trailing" = none := by rfl
example : check false "/(?i-i:a)/; /*" = none := by rfl
example : check false "/x/gg; /y/;" = none := by rfl
example : check false "/[[a]--[b]]/v;" = none := by rfl
example : check false "/(?<x>a)|(?<x>b)/u;" = none := by rfl
example : check false "/(?<é>.)\\k<é>/u;" = none := by rfl
example : check false "/\\p{Any}/u;" = none := by rfl
example : check false "/x/gi+1;" = none := by rfl
example : check false "/x/.source;" = none := by rfl
example : check false "x = /a/;" = none := by rfl
example : check false "/* text */ 1;" = none := by rfl
example : check false "notARegex" = none := by rfl
example : possibleNameCode true 0x104a4 = false := by rfl
example : possibleNameCode false 0x104a4 = true := by rfl
example : ¬ SyntaxError true "/a{2,3}/;" :=
  JsProof.Test262.Negative.RegExp.control (claim := .bounds 2 3)
    (by rfl) (.bounds (Nat.le_succ 2))
example : ¬ SyntaxError false "/.(?=.)?/;" :=
  JsProof.Test262.Negative.RegExp.control (claim := .assertion false false)
    (by rfl) .lookahead
#print axioms JsProof.Test262.Negative.RegExp.control
end JsProof.Test262.Negative.RegExp
