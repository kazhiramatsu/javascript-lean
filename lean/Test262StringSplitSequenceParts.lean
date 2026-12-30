import Test262StringSplitSequenceRun

/-! The initial prefix mutates a global property. Replay its entire
result heap, then replay one append-only allocation suffix per regex.
Each transition compares the complete world including old nodes and
auxiliary state, so a modified earlier object cannot go unnoticed. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3800000

namespace JsProof.Test262.StringSplitSequence
open Objects
open Values (Text Datum Number)
open TypedArrayBrands (Reader Tokens)
open PrimitiveHome (key)
open StringScripts (World State getter proto)
open RegExpMatch (Lookup Resolved resolve resolved)
open Strings.Composition (text)
open RegExpIterator (globalId functionPrototype)
open RegExpTextSeparator (initial Source methodId)
open WorldReplay (Delta)

structure Prefix where
  global : Object
  suffix : List Object
  deriving Lean.ToExpr

def resumeAt (nodes : Prefix) : World :=
  let h := initial.setNode globalId nodes.global
  {h with nodes := h.nodes ++ nodes.suffix}

abbrev Block (nodes : Prefix) := WorldReplay.Step (resumeAt nodes) step 1
abbrev Pending (nodes : Prefix) := WorldReplay.Pending (resumeAt nodes) step 1

theorem resume {nodes : Prefix} (here : Block nodes p ds n) (tail : Pending nodes p ds (n+1)) :
    Pending nodes p ds n := WorldReplay.resume here tail

theorem checked {p : Program} (head : beginScript p.first = some (resumeAt nodes))
    (ok : Pending nodes p.rest ds 0) : check p = true := by
  rw [check,head]
  exact WorldReplay.checked ok

end JsProof.Test262.StringSplitSequence
