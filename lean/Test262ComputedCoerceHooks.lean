import Test262ComputedCoerceSyntax

/-!
Two independent key objects in a conversion heap. Each actual method call records the original key receiver, selected closure and pre-increment counter. A failed in-body assertion throws after the increment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedCoerce
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object)
open Classes.WithComputed (Prim)
open ComputedOrder (Site Frame ValueDef Probe)
open ComputedAccess (fold Steps fold_iff)
open JsProof.Test262.Runtime (Tokens Lexeme)

open Objects.Conversion (Operations toStringKey valueOfKey)
abbrev V := Objects.Value

structure Event where
  receiver : ObjectId
  method : ObjectId
  before : Nat
  returned : Prim
  deriving Repr, DecidableEq

structure State where
  code : List (ObjectId × Hook) := []
  count : Nat := 0
  left : List Nat := []
  right : List Nat := []
  history : List Event := []
  deriving Repr

abbrev Store := Heap State

structure Keys where
  first : ObjectId
  second : ObjectId
  deriving Repr

def Keys.id (keys : Keys) (second : Bool) := if second then keys.second else keys.first

def initial : Store := {nodes := [{}],extra := {}}

def make (h : Store) (body : Hook) : ObjectId × Store :=
  let (who,h) := h.allocate {prototype := some 0}
  let (fn,h) := h.allocate {}
  let data := Descriptor.fresh (.object fn)
  let key : Object := {prototype := some 0}
  let key := if body.numeric then
    (key.put valueOfKey data).put toStringKey (.fresh (.primitive .null))
    else key.put toStringKey data
  let h := h.setNode who key
  (who,{h with extra := {h.extra with code := (fn,body)::h.extra.code}})

def prepare (p : Program) : Keys × Store :=
  let (first,h) := make initial p.first
  let (second,h) := make h p.second
  (⟨first,second⟩,h)

theorem distinct (p : Program) : (prepare p).1.first ≠ (prepare p).1.second := by
  change (1 : Nat) ≠ 3
  decide

def update (s : State) (who fn : ObjectId) (body : Hook) : State :=
  let e : Event := ⟨who,fn,s.count,body.result⟩
  let t := {s with count := s.count+1,history := e::s.history}
  match body.record with
  | .immediate _ => t
  | .push false => {t with left := s.left ++ [s.count]}
  | .push true => {t with right := s.right ++ [s.count]}

def Recording.accepted (count : Nat) : Recording → Bool
  | .immediate old => decide (old = count)
  | .push _ => true

def runBody (h : Store) (who fn : ObjectId) (body : Hook) :
    Option (Objects.Outcome State V) := do
  guard (h.extra.count < Classes.WithComputed.limit)
  let next := {h with extra := update h.extra who fn body}
  if body.record.accepted h.extra.count then
    pure (.normal (.primitive body.result.datum),next)
  else
    let (err,t) := next.allocate {}
    pure (.throwValue (.object err),t)

def callable (h : Store) : V → Bool
  | .object fn => (Classes.lookup fn h.extra.code).isSome
  | _ => false

def call (h : Store) : V → V → List V → Option (Objects.Outcome State V)
  | .object fn,.object who,[] => do
    let body ← Classes.lookup fn h.extra.code
    runBody h who fn body
  | _,_,_ => none

/-- Only own data properties and a chain miss are reachable in these key
    objects. An accessor is outside this profile. -/
def get (h : Store) (who : ObjectId) (k : Key) : Option (Objects.Outcome State V) := do
  match ← Objects.search h who k h.nodes.length with
  | none => pure (.normal .undef,h)
  | some ⟨_,.data v ..⟩ => pure (.normal v,h)
  | _ => none

def ops : Operations State := ⟨get,callable,call⟩

theorem ordinary_get {h who k answer} (ok : get h who k = some answer) (calls : Objects.Calls State) :
    Objects.Get calls h who k (.object who) h.nodes.length answer := by
  unfold get at ok
  cases hit : Objects.search h who k h.nodes.length with
  | none => rw [hit] at ok; cases ok
  | some found =>
    rw [hit] at ok
    cases found with
    | none => cases ok; exact ⟨_,Objects.search_iff.mpr hit,.absent⟩
    | some prop =>
      obtain ⟨owner,d⟩ := prop
      cases d with
      | data => cases ok; exact ⟨_,Objects.search_iff.mpr hit,.data⟩
      | accessor => cases ok

theorem increment (s : State) (who fn : ObjectId) (body : Hook) :
    (update s who fn body).count = s.count + 1 ∧
    (update s who fn body).history = ⟨who,fn,s.count,body.result⟩::s.history := by
  rcases body with ⟨numeric,old|second,result⟩
  · exact ⟨rfl,rfl⟩
  · cases second <;> exact ⟨rfl,rfl⟩

theorem raised {h : Store} {who fn numeric old result}
    (within : h.extra.count < Classes.WithComputed.limit) (mismatch : old ≠ h.extra.count) :
    ∃ err t, runBody h who fn ⟨numeric,.immediate old,result⟩ = some (.throwValue err,t) ∧
      t.extra.count = h.extra.count + 1 := by
  let next : Store := {h with extra := update h.extra who fn ⟨numeric,.immediate old,result⟩}
  refine ⟨.object (next.allocate {}).1,(next.allocate {}).2,?_,rfl⟩
  rw [runBody,guard,ite_eq_left within]
  change (if Recording.accepted h.extra.count (.immediate old) then _ else _) = _
  simp only [Recording.accepted,decide_eq_false mismatch,Bool.false_eq_true,ite_false]
  rfl

end JsProof.Test262.ComputedCoerce
