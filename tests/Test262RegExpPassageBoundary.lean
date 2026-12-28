import Test262RegExpPassage
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpPassage.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_flags : accepted "var src = \"a\" +\n   \"b\" +\n   \"a\" +\n   \"b\"\nvar EXPECTED=2;\nvar pat=/ab/gi;\nvar count=0;\ndo { var item = pat.exec(src); if (item !== null) { count++; } else { break; } } while (1);\nassert.sameValue(count,EXPECTED,\"total\");" = false := by kernel_rfl

theorem excluded_plain : accepted "var src = \"a\" +\n   \"b\" +\n   \"a\" +\n   \"b\"\nvar EXPECTED=2;\nvar pat=/ab/;\nvar count=0;\ndo { var item = pat.exec(src); if (item !== null) { count++; } else { break; } } while (1);\nassert.sameValue(count,EXPECTED,\"total\");" = false := by kernel_rfl

theorem excluded_shadow : accepted "var src = \"a\" +\n   \"b\" +\n   \"a\" +\n   \"b\"\nvar EXPECTED=2;\nvar pat=/ab/g;\nvar count=0;\ndo { var src = pat.exec(src); if (src !== null) { count++; } else { break; } } while (1);\nassert.sameValue(count,EXPECTED,\"total\");" = false := by kernel_rfl

theorem excluded_target : accepted "var src = \"a\" +\n   \"b\" +\n   \"a\" +\n   \"b\"\nvar count=2;\nvar pat=/ab/g;\nvar count=0;\ndo { var item = pat.exec(src); if (item !== null) { count++; } else { break; } } while (1);\nassert.sameValue(count,count,\"total\");" = false := by kernel_rfl

theorem excluded_unsafe : accepted "var src = \"a\" +\n   \"b\" +\n   \"a\" +\n   \"b\"\nvar Object=2;\nvar pat=/ab/g;\nvar count=0;\ndo { var item = pat.exec(src); if (item !== null) { count++; } else { break; } } while (1);\nassert.sameValue(count,Object,\"total\");" = false := by kernel_rfl

theorem excluded_dangling : accepted "var src = \"a\" +\n   \"b\" +\n   \"a\" +\n   \"b\"+\nvar EXPECTED=2;\nvar pat=/ab/g;\nvar count=0;\ndo { var item = pat.exec(src); if (item !== null) { count++; } else { break; } } while (1);\nassert.sameValue(count,EXPECTED,\"total\");" = false := by kernel_rfl

theorem excluded_line : accepted "var src = \"a\" +\n   \"b\" +\n   \"a\" +\n   \"b\"\nvar EXPECTED=2;\nvar pat=/ab/g;\nvar count=0;\ndo { var item = pat.exec(src); if (item !== null) { count\n++; } else { break; } } while (1);\nassert.sameValue(count,EXPECTED,\"total\");" = false := by kernel_rfl

theorem excluded_truncated : accepted "var src = \"a\" +\n   \"b\" +\n   \"a\" +\n   \"b\"\nvar EXPECTED=2;\nvar pat=/ab/g;\nvar count=0;\ndo { var item = pat.exec(src); if (item !== null) { count++; } else { break; } } while (1);\nassert.sameValue(count,EXPECTED,\"total\")" = false := by kernel_rfl

theorem excluded_wrapped : accepted "var src = fn(\"a\") +\n   \"b\" +\n   \"a\" +\n   \"b\"\nvar EXPECTED=2;\nvar pat=/ab/g;\nvar count=0;\ndo { var item = pat.exec(src); if (item !== null) { count++; } else { break; } } while (1);\nassert.sameValue(count,EXPECTED,\"total\");" = false := by kernel_rfl

theorem excluded_post : accepted "var src = \"a\" +\n   \"b\" +\n   \"a\" +\n   \"b\"\nvar EXPECTED=2;\nvar pat=/ab/g;\nvar count=0;\ndo { var item = pat.exec(src); if (item !== null) { count++; } else { break; } } while (1);\nassert.sameValue(count,EXPECTED,\"total\");\ncount=42;" = false := by kernel_rfl

end JsProof.Test262.RegExpPassage.Boundary

#print axioms JsProof.Test262.RegExpPassage.Boundary.excluded_flags
#print axioms JsProof.Test262.RegExpPassage.Boundary.excluded_plain
#print axioms JsProof.Test262.RegExpPassage.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpPassage.Boundary.excluded_target
#print axioms JsProof.Test262.RegExpPassage.Boundary.excluded_unsafe
#print axioms JsProof.Test262.RegExpPassage.Boundary.excluded_dangling
#print axioms JsProof.Test262.RegExpPassage.Boundary.excluded_line
#print axioms JsProof.Test262.RegExpPassage.Boundary.excluded_truncated
#print axioms JsProof.Test262.RegExpPassage.Boundary.excluded_wrapped
#print axioms JsProof.Test262.RegExpPassage.Boundary.excluded_post
