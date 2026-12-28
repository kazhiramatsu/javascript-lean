import Test262RegExpTextSeparatorRead

/-! The certificate may propose a suffix of allocated nodes for
each comparison. Each proof checks the entire transition. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpTextSeparator.Cuts
open WorldReplay (Delta)

def size := 1
abbrev Step := WorldReplay.Step initial step size
abbrev Pending := WorldReplay.Pending initial step size

theorem resume (here : Step p ds n) (tail : Pending p ds (n+1)) : Pending p ds n :=
  WorldReplay.resume here tail

theorem checked {p : Program} (ne : p.isEmpty = false) (ok : Pending p ds 0) :
    check p = true := by rw [check,ne]; exact WorldReplay.checked ok

end JsProof.Test262.RegExpTextSeparator.Cuts
