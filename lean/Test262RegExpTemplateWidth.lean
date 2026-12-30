import Test262TemplateValuesSection

/-! Scan a complete no-substitution template. Carry a byte count so
one token does not traverse the suffix just to compute its width.
The decoded template is justified by the common TemplateValues
section relation, including treatment of invalid escapes and holes. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpTemplateScan
open TemplateValues (Input Segment Section sectionAt unit)

def count : Nat → Input → Option (Segment × Nat × Input)
  | 0,_ | _+1,[] => none
  | n+1,c::cs => do
    let (p,t) ← unit c cs
    match p with
    | .stop .final => return (.empty,1,t)
    | .stop .hole => none
    | .unit a width =>
      let (b,w,rest) ← count n t
      return (a.append b,width+1+w,rest)

theorem counted {n xs s w t} (ok : count n xs = some (s,w,t)) :
    sectionAt n xs = some (s,.final,t) := by
  induction n generalizing xs s w with
  | zero => cases ok
  | succ n ih =>
    cases xs with
    | nil => cases ok
    | cons c cs =>
      rw [count] at ok
      obtain ⟨⟨p,u⟩,hit,b⟩ := Objects.Assign.bind_some_iff.mp ok
      rw [sectionAt,hit]
      cases p with
      | stop k => cases k <;> cases b;rfl
      | unit a width =>
        obtain ⟨⟨s,w,rest⟩,next,last⟩ := Objects.Assign.bind_some_iff.mp b
        cases last
        exact Objects.Assign.bind_some_iff.mpr ⟨_,rfl,Objects.Assign.bind_some_iff.mpr ⟨_,ih next,rfl⟩⟩

def cooked (cs : Input) : Option (Values.Text × Nat × Input) := do
  let (s,n,t) ← count 512 cs
  let x ← s.cooked
  return (x,n+1,t)

theorem read_template (ok : cooked cs = some (x,n,t)) :
    ∃ s, Section cs s .final t ∧ s.cooked = some x ∧ Values.Text.Valid x := by
  obtain ⟨⟨s,w,u⟩,a,b⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨v,hit,done⟩ := Objects.Assign.bind_some_iff.mp b
  cases done
  have sec := TemplateValues.sound (counted a)
  exact ⟨s,sec,hit,sec.valid.2 _ hit⟩

end JsProof.Test262.RegExpTemplateScan
