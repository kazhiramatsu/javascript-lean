import Test262ErrorRenderRealm

/-!
Look up the active Error constructor's prototype, allocate an instance and optionally assign name. The inherited name is writable, so the new own property is enumerable. The message created by the constructor is non-enumerable. Ordinary Get follows the chain for each absent own field.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErrorRender
open JsProof.Values JsProof.Objects
open Objects.ErrorText (nameKey messageKey defaultName join)
open Objects.Conversion (toStringKey)
open GlobalVisibility (ascii varKey)

structure Input where
  name : Option Text
  message : Option Text
  deriving Lean.ToExpr

def Input.title (x : Input) := x.name.getD defaultName
def Input.body (x : Input) := x.message.getD []
def Input.answer (x : Input) := join x.title x.body
def Input.valid (x : Input) := well x.title x.body

def Input.fresh (x : Input) := (allocate initial x.message).2

def Input.ready (x : Input) : Store :=
  match x.name with
  | none => x.fresh
  | some s => x.fresh.setNode 5 ((make 1 x.message).put nameKey (.fresh (text s)))

def Changed (x : Input) (call : Calls (List ObjectId)) : Prop :=
  match x.name with
  | none => x.ready = x.fresh ∧ (make 1 x.message).own nameKey = none
  | some s => Set call x.fresh 5 nameKey (text s) (.object 5) 2 (.normal true,x.ready) ∧
      ∃ o, x.ready.node 5 = some o ∧ o.own nameKey = some (.fresh (text s))

theorem assigned (x : Input) (call : Calls (List ObjectId)) : Changed x call := by
  rcases x with ⟨name,m⟩
  have miss : (make 1 m).own nameKey = none := by cases m <;> rfl
  cases name with
  | none => exact ⟨rfl,miss⟩
  | some s =>
    have node : ((allocate initial m).2).node 5 = some (make 1 m) := rfl
    have parent : ((allocate initial m).2).node 1 = some errorPrototype := rfl
    have inherited : errorPrototype.own nameKey = some (.data (text defaultName) true false true) := rfl
    exact ⟨⟨_,.parent node miss rfl (.own parent inherited),.data (.create node miss rfl)⟩,
      _,Heap.node_setNode node _,Object.own_put _ _ _⟩

theorem made (x : Input) (construct : Bool) (call : Calls (List ObjectId)) :
    create call initial construct x.message = some (5,x.fresh) ∧ initial.node 5 = none ∧
    x.fresh.node 5 = some (make 1 x.message) ∧ ownsData x.ready 5 = true ∧ Changed x call := by
  refine ⟨same_allocation rfl call x.message construct,rfl,rfl,?_,assigned _ _⟩
  rcases x with ⟨n,m⟩
  cases n <;> rfl

theorem read_title (x : Input) (call : Calls (List ObjectId)) :
    Get call x.ready 5 nameKey (.object 5) x.ready.nodes.length (.normal (text x.title),x.ready) := by
  rcases x with ⟨name,m⟩
  cases name with
  | some s =>
    let o := (make 1 m).put nameKey (.fresh (text s))
    exact ⟨_,.own (n:=5) (o:=o) rfl (Object.own_put _ _ _),.data⟩
  | none =>
    have miss : (make 1 m).own nameKey = none := by cases m <;> rfl
    have inherited : errorPrototype.own nameKey = some (.data (text defaultName) true false true) := rfl
    exact ⟨_,.parent (o:=make 1 m) rfl miss rfl (.own (n:=4) (o:=errorPrototype) rfl inherited),.data⟩

theorem read_body (x : Input) (call : Calls (List ObjectId)) :
    Get call x.ready 5 messageKey (.object 5) x.ready.nodes.length (.normal (text x.body),x.ready) := by
  rcases x with ⟨name,m⟩
  cases m with
  | some s =>
    have direct : (make 1 (some s)).own messageKey = some (.data (text s) true false true) := rfl
    cases name with
    | none => exact ⟨_,.own (n:=5) (o:=make 1 (some s)) rfl direct,.data⟩
    | some n =>
      exact ⟨_,.own (n:=5) (o:=(make 1 (some s)).put nameKey (.fresh (text n))) rfl
        ((Object.own_put_other _ (by decide +kernel : messageKey ≠ nameKey) _).trans direct),.data⟩
  | none =>
    have inherited : errorPrototype.own messageKey = some (.data (text []) true false true) := rfl
    cases name with
    | none => exact ⟨_,.parent (o:=make 1 none) rfl rfl rfl
        (.own (n:=4) (o:=errorPrototype) rfl inherited),.data⟩
    | some n => exact ⟨_,.parent (o:=(make 1 none).put nameKey (.fresh (text n))) rfl rfl rfl
        (.own (n:=4) (o:=errorPrototype) rfl inherited),.data⟩

theorem inherited (x : Input) (call : Calls (List ObjectId)) :
    Get call x.ready 5 toStringKey (.object 5) 2 (.normal (.object 2),x.ready) := by
  have slot : errorPrototype.own toStringKey = some (.data (.object 2) true false true) := rfl
  rcases x with ⟨n,m⟩
  have no : (make 1 m).own toStringKey = none := by cases m <;> rfl
  cases n with
  | none => exact ⟨_,.parent (o:=make 1 m) rfl no rfl (.own (o:=errorPrototype) rfl slot),.data⟩
  | some s =>
    exact ⟨_,.parent (o:=(make 1 m).put nameKey (.fresh (text s))) rfl
      ((Object.own_put_other _ (by decide +kernel : toStringKey ≠ nameKey) _).trans no) rfl
      (.own (o:=errorPrototype) rfl slot),.data⟩

theorem normal (x : Input) (valid : x.valid = true)
    (op : Strings.Ops (List ObjectId)) (call : Calls (List ObjectId)) :
    ErrorText.invoke op call x.ready (.object 5) = some (.normal (text x.answer),x.ready) := by
  rw [Input.valid,well,Bool.and_eq_true,Bool.and_eq_true] at valid
  exact joined ⟨text_field (read_title x call) valid.1.1,text_field (read_body x call) valid.1.2⟩ valid.2

end JsProof.Test262.ErrorRender
