import Test262Descriptor

/-! ECMA-262 2025 §12.10. Admit a restricted automatic semicolon
insertion site after a closing brace. The following token must have a
line terminator before it and must start an independent statement.
No special case for call, member or arithmetic continuations. Preserve
the original token stream for adjacency and restricted productions. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorLine
open DescriptorScripts (Statement Modes Completes)

def starter : String → Bool
  | "var" | "Object" | "Reflect" | "assert" | "verifyProperty" | "verifyEqualTo"
  | "verifyWritable" | "verifyNotWritable" | "verifyEnumerable" | "verifyNotEnumerable"
  | "verifyConfigurable" | "verifyNotConfigurable" => true
  | _ => false

def boundary : Lex.Token → Lex.Tokens → Bool
  | ⟨.rc,_,_⟩,⟨.word s,_,true⟩ :: _ => starter s
  | _,_ => false

def insert : Lex.Tokens → Bool × List Lex.Kind
  | [] => (false,[])
  | t::tail =>
    let (changed,ks) := insert tail
    if boundary t tail then (true,t.kind :: .semi :: ks) else (changed,t.kind::ks)

inductive Separated : Lex.Tokens → Bool → List Lex.Kind → Prop where
  | nil : Separated [] false []
  | keep {t ts changed ks} : boundary t ts = false → Separated ts changed ks →
      Separated (t::ts) changed (t.kind::ks)
  | line {i flag s j ts changed ks} : starter s = true →
      Separated (⟨.word s,j,true⟩::ts) changed ks →
      Separated (⟨.rc,i,flag⟩::⟨.word s,j,true⟩::ts) true (.rc::.semi::ks)

theorem inserted (ts : Lex.Tokens) : Separated ts (insert ts).1 (insert ts).2 := by
  induction ts with
  | nil => exact .nil
  | cons t ts ih =>
    rw [insert]
    cases ok : boundary t ts with
    | false => exact .keep ok ih
    | true =>
      unfold boundary at ok
      split at ok
      · exact .line ok ih
      · cases ok

theorem reversible {ts changed ks} (ok : Separated ts changed ks) :
    insert ts = (changed,ks) := by
  induction ok with
  | nil => rfl
  | keep no _ ih => rw [insert,ih,no];rfl
  | line yes _ ih =>
    rw [insert,ih]
    exact ite_eq_left yes

def parse (ts : Lex.Tokens) : Option (List Statement) := do
  guard (DescriptorScripts.contiguous ts)
  let (changed,ks) := insert ts
  guard changed
  DescriptorScripts.Parser.statements ks.length ks

theorem parsed {ts p} : parse ts = some p ↔
    DescriptorScripts.contiguous ts = true ∧
      ∃ ks, Separated ts true ks ∧ DescriptorScripts.Parser.statements ks.length ks = some p := by
  unfold parse
  rw [DescriptorScripts.guard_then]
  apply and_congr_right
  intro _
  have witness := inserted ts
  cases h : insert ts with
  | mk changed ks =>
    rw [h] at witness
    constructor
    · intro ok
      obtain ⟨yes,body⟩ := DescriptorScripts.guard_then.mp ok
      cases yes
      exact ⟨ks,witness,body⟩
    · rintro ⟨actual,proof,read⟩
      cases h.symm.trans (reversible proof)
      exact DescriptorScripts.guard_then.mpr ⟨rfl,read⟩

abbrev check := DescriptorScripts.check

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts ks p, LexedWith SearchScripts.lexAll strict effective ts ∧
    DescriptorScripts.contiguous ts = true ∧ Separated ts true ks ∧
    DescriptorScripts.Parser.statements ks.length ks = some p ∧ Completes strict helper p

theorem pass {src header body : String} {ts : Lex.Tokens} {p : List Statement}
    {m : Modes} {helper : Bool} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : SearchScripts.lexAll body = .ok ts) (read : parse ts = some p)
    (evaluated : check m helper p = true) (strict : Bool) (required : m.includes strict = true) :
    Pass helper strict (script strict src) := by
  obtain ⟨legal,ks,split,syntaxOK⟩ := parsed.mp read
  exact ⟨ts,ks,p,lexedWith SearchScripts.lexAll bind comment tokenized strict,legal,split,
    syntaxOK,DescriptorScripts.check_iff.mp evaluated strict required⟩

end JsProof.Test262.DescriptorLine
