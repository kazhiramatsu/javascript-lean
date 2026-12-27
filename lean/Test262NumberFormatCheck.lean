import Test262NumberFormatResolve

/-!
All literal messages must parse. They are unobservable on success.
The catch-only range path requires the method itself to throw before
the assignment or the following failure statement can finish.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.NumberFormat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State Brand put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)

def matchesCheck : Check → Reply → Bool
  | .text want,.ok s => decide (s = want)
  | .stringOf n,.ok s => decide (render (.shortest false) n = some s)
  | .typeOf want,.ok _ => decide (want = GeneratorMeta.ascii "string")
  | .raises fault,.error e => decide (e = fault)
  | .caught,.error e => decide (e = .rangeError)
  | _,_ => false

def Meets : Check → Reply → Prop
  | .text want,.ok s => s = want
  | .stringOf n,.ok s => render (.shortest false) n = some s ∧ Spells (.shortest false) s n
  | .typeOf want,.ok _ => want = GeneratorMeta.ascii "string"
  | .raises fault,.error e => e = fault
  | .caught,.error e => e = .rangeError
  | _,_ => False

def length (h : World) (own : Bool) : Option V := do
  direct h .toFixed Brand.number.prototype
  let i := Method.toFixed.id
  if own then
    let o ← h.node i
    return flag (o.own Assign.lengthKey).isSome
  ObjectBox.read h i Assign.lengthKey

def Observed (h : World) (own : Bool) (v : V) :=
  ClassBoxed.Data h Brand.number.prototype (key "toFixed") (.object Method.toFixed.id) ∧
  (if own then ∃ o, h.node Method.toFixed.id = some o ∧ v = flag (o.own Assign.lengthKey).isSome
   else ClassBoxed.Data h Method.toFixed.id Assign.lengthKey v)

def run (cls : Option Layout) (h : World) : Command → Option World
  | .init x item => do
    let (v,t) ← eval h item
    return put t x v
  | .derived n => do
    let c ← cls
    ClassBoxed.create .number c h "n" [.primitive (.number n)]
  | .alias m => do
    direct h m Brand.number.prototype
    return put h m.label (.object m.id)
  | .reset => do
    let _ ← ObjectBox.lookup h "calls"
    return put h "calls" (num 0)
  | .test req check => do
    let (out,t) ← perform h req
    guard (matchesCheck check out)
    return t
  | .count x => do
    let v ← ObjectBox.lookup h "calls"
    guard (decide (v = .primitive (.number x)))
    return h
  | .ownLength present => do
    let v ← length h true
    guard (decide (v = flag present))
    return h
  | .length n => do
    let v ← length h false
    guard (decide (v = .primitive (.number n)))
    return h

def Step (cls : Option Layout) (h t : World) : Command → Prop
  | .init x item => ∃ v u, Evaluated h v u item ∧ t = put u x v
  | .derived n => ∃ c, cls = some c ∧
      ClassBoxed.Created .number c h "n" [.primitive (.number n)] t
  | .alias m => ClassBoxed.Data h Brand.number.prototype (key m.label) (.object m.id) ∧
      t = put h m.label (.object m.id)
  | .reset => ∃ old, ObjectBox.lookup h "calls" = some old ∧ t = put h "calls" (num 0)
  | .test req check => ∃ out, Performed h req out t ∧ Meets check out
  | .count x => ObjectBox.lookup h "calls" = some (.primitive (.number x)) ∧ t = h
  | .ownLength present => Observed h true (flag present) ∧ t = h
  | .length n => Observed h false (.primitive (.number n)) ∧ t = h

variable {h t : World} {v : V} {out : Reply} {check : Check} {own : Bool}
  {cls : Option Layout} {cmd : Command}

theorem matches_iff : matchesCheck check out = true ↔ Meets check out := by
  cases check <;> cases out <;> simp only [matchesCheck,Meets,decide_eq_true_eq,Bool.false_eq_true]
  exact ⟨fun seen => ⟨seen,spells True.intro seen⟩,fun ok => ok.1⟩

theorem observed_iff : length h own = some v ↔ Observed h own v := by
  constructor
  · intro ok
    obtain ⟨⟨⟩,got,ok⟩ := unpack ok
    refine ⟨direct_iff.mp got,?_⟩
    cases own with
    | false => exact ClassBoxed.data_iff.mp ok
    | true =>
      obtain ⟨_,node,done⟩ := unpack ok
      cases done
      exact ⟨_,node,rfl⟩
  · rintro ⟨got,seen⟩
    refine repack (direct_iff.mpr got) ?_
    cases own with
    | false => exact ClassBoxed.data_iff.mpr seen
    | true =>
      obtain ⟨_,node,rfl⟩ := seen
      exact repack node rfl

theorem step_iff : run cls h cmd = some t ↔ Step cls h t cmd := by
  cases cmd with
  | init _ _ =>
    constructor
    · intro ok
      obtain ⟨⟨_,_⟩,got,done⟩ := unpack ok
      cases done;exact ⟨_,_,eval_iff.mp got,rfl⟩
    · rintro ⟨_,_,got,rfl⟩;exact repack (eval_iff.mpr got) rfl
  | derived _ =>
    constructor
    · intro ok
      obtain ⟨_,layout,made⟩ := unpack ok
      exact ⟨_,layout,ClassBoxed.create_iff.mp made⟩
    · rintro ⟨_,layout,made⟩;exact repack layout (ClassBoxed.create_iff.mpr made)
  | alias _ =>
    constructor
    · intro ok
      obtain ⟨⟨⟩,got,done⟩ := unpack ok
      cases done;exact ⟨direct_iff.mp got,rfl⟩
    · rintro ⟨got,rfl⟩;exact repack (direct_iff.mpr got) rfl
  | reset =>
    constructor
    · intro ok
      obtain ⟨_,old,done⟩ := unpack ok
      cases done;exact ⟨_,old,rfl⟩
    · rintro ⟨_,old,rfl⟩;exact repack old rfl
  | test _ _ =>
    constructor
    · intro ok
      obtain ⟨⟨_,_⟩,ran,ok⟩ := unpack ok
      obtain ⟨_,seen,done⟩ := unpack ok
      cases done;exact ⟨_,perform_iff.mp ran,matches_iff.mp (guarded seen)⟩
    · rintro ⟨_,ran,seen⟩
      exact repack (perform_iff.mpr ran)
        (repack (x := ()) (by rw [matches_iff.mpr seen];rfl) rfl)
  | count _ =>
    constructor
    · intro ok
      obtain ⟨_,read,ok⟩ := unpack ok
      obtain ⟨_,seen,done⟩ := unpack ok
      cases done
      rw [of_decide_eq_true (guarded seen)] at read
      exact ⟨read,rfl⟩
    · rintro ⟨read,rfl⟩
      exact repack read (repack (x := ()) (by rw [decide_eq_true rfl];rfl) rfl)
  | ownLength _ | length _ =>
    constructor
    · intro ok
      obtain ⟨_,read,ok⟩ := unpack ok
      obtain ⟨_,seen,done⟩ := unpack ok
      cases done
      rw [of_decide_eq_true (guarded seen)] at read
      exact ⟨observed_iff.mp read,rfl⟩
    · rintro ⟨read,rfl⟩
      exact repack (observed_iff.mpr read) (repack (x := ()) (by rw [decide_eq_true rfl];rfl) rfl)
end JsProof.Test262.NumberFormat
