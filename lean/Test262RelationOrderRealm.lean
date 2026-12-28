import Test262RelationOrderSyntax

/-!
Projection to the keys used by these closed scripts. Object, Function, Array, Number, String, Boolean, Error, TypeError and ReferenceError occupy slots 0 through 8. Their prototypes are nine slots later. Function.prototype owns the non-writable @@hasInstance method. No accessors on the projected paths. The global object is used only as an instanceof target.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RelationOrder
open Values (Text Datum Number)
open Objects

structure State where
  sloppy : Bool
  env : List (String × V) := []
  functions : List (ObjectId × Body) := []
  deriving Repr

abbrev Store := Heap State

def maxValue : Number :=
  .signed false ⟨Values.Binary64.infinity - 1, by decide⟩

def tag : Key := .symbol 0
def method : ObjectId := 18

def prop (v : V) := Descriptor.data v true false true
def constructor (i : ObjectId) (extra : List (Key × Descriptor) := [])
    (base : ObjectId := 10) : Object :=
  {prototype := some base, properties := (key "prototype",.data (.object (i+9)) false false false)::extra}

def proto (i : ObjectId) (base : Option ObjectId := some 9)
    (extra : List (Key × Descriptor) := []) : Object :=
  {prototype := base, properties := (key "constructor",prop (.object i))::extra}

def initial (sloppy : Bool) : Store :=
  ⟨[constructor 0,constructor 1,constructor 2,
    constructor 3 [(key "MAX_VALUE",.data (.primitive (.number maxValue)) false false false)],
    constructor 4,constructor 5,constructor 6,constructor 7 [] 6,constructor 8 [] 6,
    proto 0 none [(key "valueOf",prop (.object 21))],
    proto 1 (some 9) [(tag,.data (.object method) false false false)],
    proto 2,proto 3,proto 4,proto 5,proto 6,proto 7 (some 15),proto 8 (some 15),
    {prototype := some 10},{prototype := some 9},{prototype := some 9},{prototype := some 10}],
    {sloppy}⟩

def dormant : Calls State := fun _ _ _ h => (.typeError,h)

def read (h : Store) (id : ObjectId) (k : Key) : Option (Outcome State V) :=
  get dormant h id k (.object id) h.nodes.length

def write (h : Store) (id : ObjectId) (k : Key) (v : V) : Option Store := do
  let (.normal true,t) ← set dormant h id k v (.object id) h.nodes.length | none
  pure t

theorem read_iff {h : Store} {id k out} :
    read h id k = some out ↔ Get dormant h id k (.object id) h.nodes.length out :=
  get_iff.symm

theorem write_iff {h t : Store} {id k v} :
    write h id k v = some t ↔ Set dormant h id k v (.object id) h.nodes.length (.normal true,t) := by
  constructor
  · intro success
    obtain ⟨⟨result,after⟩,hit,ok⟩ := Assign.bind_some_iff.mp success
    cases result with
    | normal b => cases b <;> cases ok; exact set_iff.mpr hit
    | _ => cases ok
  · intro r
    exact Assign.bind_some_iff.mpr ⟨_,set_iff.mp r,rfl⟩

def callable (h : Store) (id : ObjectId) :=
  id ≤ 8 || id == 10 || id == method || id == 21 || (h.extra.functions.lookup id).isSome

def ordinary : HasInstance.Ops State where
  callable := callable
  target := fun _ _ => none
  delegate := fun _ _ _ => none
  prototype := fun h i => read h i (key "prototype")
  walk := HasInstance.ordinaryWalk

def instanceOps : InstanceOps State where
  ordinary := ordinary
  handler := fun h i => read h i tag
  invoke h fn self arg :=
    if fn == method then HasInstance.run ordinary h (.object self) arg else none

theorem inherited {h t : Store} {i : ObjectId} {arg : V} {out : Outcome State Bool}
    (gets : Get dormant h i tag (.object i) h.nodes.length (.normal (.object method),t)) :
    instanceOps.run h arg (.object i) = some out ↔
      HasInstance.ResultOf ordinary t (.object i) arg out := by
  have valid : instanceOps.ordinary.callable t method = true := by rfl
  have hit : instanceOps.handler h i = some (.normal (.object method),t) := read_iff.mpr gets
  rw [InstanceOps.forwarded hit valid]
  exact HasInstance.run_iff

theorem inherited_primitive {h t : Store} {i : ObjectId} {d : Datum}
    (gets : Get dormant h i tag (.object i) h.nodes.length (.normal (.object method),t))
    (fn : callable t i = true) :
    instanceOps.run h (.primitive d) (.object i) = some (.normal false,t) := by
  apply (inherited gets).mpr
  apply HasInstance.run_iff.mp
  exact HasInstance.primitive fn rfl (by intro j eq; cases eq)

theorem walked {h t : Store} {i v p : ObjectId} {b : Bool}
    (fn : callable h i = true)
    (got : Get dormant h i (key "prototype") (.object i) h.nodes.length (.normal (.object p),h))
    (ok : HasInstance.ResultOf ordinary h (.object i) (.object v) (.normal b,t)) :
    t = h ∧ (b = true ↔ Reach h v p) := by
  have forward := HasInstance.run_iff.mpr ok
  have path : HasInstance.route ordinary h (.object i) (.object v) = .inspect i v := by
    change (if callable h i then _ else _) = _
    rw [ite_eq_left fn]; rfl
  have lookup : ordinary.prototype h i = some (.normal (.object p),h) := read_iff.mpr got
  simp only [HasInstance.run,path,lookup] at forward
  exact HasInstance.ordinary_iff (p := p) forward

def keyOf : V → Option Key
  | .primitive (.flag b) => if b then some (key "true") else none
  | .primitive .undef => some (key "undefined")
  | .primitive .null => some (key "null")
  | .primitive (.number n) => if n = Number.posInfinity then some (key "Infinity") else none
  | .primitive (.text t) => if (display t).isSome then some (.string t) else none
  | _ => none

def operate (h : Store) (left right : V) : Operator → Option (Outcome State Bool)
  | .instanceOf => instanceOps.run h left right
  | .member => if right = .object 20 then none else Member.run keyOf h left right

def Operated (h : Store) (left right : V) (op : Operator) (out : Outcome State Bool) :=
  match op with
  | .instanceOf => instanceOps.Applied h left right out
  | .member => right ≠ Objects.Value.object 20 ∧ Member.Applied keyOf h left right out

theorem operate_iff {h : Store} {left right op out} :
    operate h left right op = some out ↔ Operated h left right op out := by
  cases op with
  | instanceOf => exact InstanceOps.run_iff
  | member =>
    unfold operate Operated
    by_cases id : right = .object 20
    · rw [ite_eq_left id]; exact ⟨fun r => (by cases r), fun r => False.elim (r.1 id)⟩
    · rw [ite_eq_right id]
      exact ⟨fun r => ⟨id,Member.run_iff.mp r⟩,fun r => Member.run_iff.mpr r.2⟩

end JsProof.Test262.RelationOrder
