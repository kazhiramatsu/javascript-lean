import Test262SmTargetDefaultsRead

/-!
Prove that the outer and nested function source texts are slices of the original input and that the parenthesized eval source is checked as an expression.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTargetDefaults
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Lexeme)
open AsyncSourceText (Token Stream Tokens take capture literal Definition stringify)
open GeneratorMeta (unpack guarded repack)

theorem found {ts t g} (ok : group ts = some (g,t)) :
    ∃ tail, Captured ts tail g.definition := by
  obtain ⟨⟨x,tail⟩,first,ok⟩ := unpack ok
  obtain ⟨⟨a,n,b,u⟩,_,ok⟩ := unpack ok
  cases ok
  exact ⟨tail,extract_iff.mp first⟩

def Occurs (s : Stream) (x : Checked) :=
  ∃ ts t pre post, Captured ts t x ∧ s.render = pre ++ x.source ++ post

theorem members {s p} (ok : parse s = some p) :
    Occurs s p.root.definition ∧ Occurs s p.inner.definition := by
  obtain ⟨⟨top,t⟩,first,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨⟨wrapper,t⟩,_,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨start,_,ok⟩ := unpack ok
  obtain ⟨before,lead,ok⟩ := unpack ok
  obtain ⟨⟨inner,u⟩,second,ok⟩ := unpack ok
  obtain ⟨r,_,ok⟩ := unpack ok
  cases r with
  | cons => cases ok
  | nil =>
    cases ok
    obtain ⟨t,c⟩ := found first
    obtain ⟨prefixText,slice⟩ := (c.spelling s.trailing).2
    obtain ⟨v,d⟩ := found second
    obtain ⟨a,left⟩ := AsyncSourceText.source_bounds (raw:=s.trailing) lead
    obtain ⟨b,right⟩ := (d.spelling s.trailing).2
    refine ⟨⟨s.tokens,t,prefixText,_,c,slice⟩,⟨start,v,a ++ before ++ b,(Stream.mk v s.trailing).render,d,?_⟩⟩
    rw [right] at left
    rw [← List.append_assoc,← List.append_assoc] at left
    exact left

def wrapped (x : Checked) := [40] ++ x.source ++ [41]

def expression (s : Stream) : Option Checked := do
  let (x,t) ← extract (←take [.lp] s.tokens)
  let [] ← take [.rp] t | none
  pure x

def decode (s : Text) : Option Checked := do
  let cs := s.map Char.ofNat
  guard (Negative.ascii cs)
  guard (cs.map Char.toNat = s)
  let scanned ← AsyncSourceText.scan (cs.length+1) false cs
  guard (scanned.render = s)
  expression scanned

def Parsed (s : Text) (x : Checked) :=
  let cs := s.map Char.ofNat
  Negative.ascii cs = true ∧ cs.map Char.toNat = s ∧
    ∃ u, AsyncSourceText.Scanned false cs u ∧
      AsyncSourceText.scan (cs.length+1) false cs = some u ∧ u.render = s ∧
      expression u = some x

theorem passed {p : Prop} [Decidable p] (hp : p) : (guard p : Option Unit) = some () := by
  unfold guard
  rw [ite_eq_left hp]
  rfl

theorem decode_iff {s x} : decode s = some x ↔ Parsed s x := by
  have allowed : ∀ {p : Prop} [Decidable p] {u}, (guard p : Option Unit) = some u → p := by
    intro p inst u valid
    unfold guard at valid
    split at valid
    · assumption
    · cases valid
  constructor
  · intro ok
    obtain ⟨_,ascii,ok⟩ := unpack ok
    obtain ⟨_,chars,ok⟩ := unpack ok
    obtain ⟨u,scan,ok⟩ := unpack ok
    obtain ⟨_,render,ok⟩ := unpack ok
    exact ⟨allowed ascii,allowed chars,u,AsyncSourceText.scan_sound scan,scan,allowed render,ok⟩
  · rintro ⟨ascii,chars,u,_,scan,render,ok⟩
    exact repack (passed ascii) (repack (passed chars) (repack scan (repack (passed render) ok)))

end JsProof.Test262.SmTargetDefaults
