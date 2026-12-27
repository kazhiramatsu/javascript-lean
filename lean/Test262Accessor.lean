import Test262AccessorInput

/-! A nonempty whole Script contains a descriptor and must both invoke
a callback method and check observations. The optional empty constructor
is inaccessible as a regular value. Its only uses are prototype
replacement and new Con(), which requires a known prototype. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.AccessorScripts
open CallbackScripts

abbrev Statement := CallbackScripts.Statement

namespace Parser

private def statements (declared : Bool) : Nat → Tokens → Option (List Statement)
  | _, [] => some []
  | 0, _ => none
  | fuel+1, .word "var" :: .word "Con" :: .gt :: .word "function" ::
      .lp :: .rp :: .lc :: .rc :: .semi :: xs => do
    guard (!declared)
    statements true fuel xs
  | fuel+1, .word "Con" :: .dot :: .word "prototype" :: .gt :: .word id :: .semi :: xs => do
    guard (declared && localName id)
    return .setPrototype id :: (← statements declared fuel xs)
  | fuel+1, xs => do
    let (s,tail) ← statement xs
    return s :: (← statements declared fuel tail)

def all (ts : Lex.Tokens) := statements false ts.length (ts.map Lex.Token.kind)

end Parser

def defines : Statement → Bool
  | .define _ => true
  | _ => false

def parse (ts : Lex.Tokens) : Option (List Statement) := do
  let ss ← Parser.all ts
  guard (ss.any defines)
  return ss

def check := CallbackScripts.check

theorem definition {ts : Lex.Tokens} {ss : List Statement} (parsed : parse ts = some ss) :
    ss.any defines = true := by
  unfold parse at parsed
  obtain ⟨items,_,rest⟩ := Objects.Assign.bind_some_iff.mp parsed
  cases hit : items.any defines with
  | false => rw [hit] at rest; cases rest
  | true =>
    rw [hit] at rest
    cases rest
    exact hit

def Pass (strictMode : Bool) (effective : String) : Prop :=
  ∃ a b ts ss, LexedWith (AccessorScan.lexCut a b) strictMode effective ts ∧
    parse ts = some ss ∧ ss.any defines = true ∧ CallbackScripts.Completes ss

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens} {ss : List Statement}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : AccessorScan.lexCut a b body = .ok ts) (parsed : parse ts = some ss)
    (ok : check ss = true) (strictMode : Bool) :
    Pass strictMode (script strictMode src) :=
  ⟨a,b,ts,ss,lexedWith _ bind comment tokens strictMode,parsed,definition parsed,
    (CallbackScripts.completes_iff ss).mp ok⟩

end JsProof.Test262.AccessorScripts
