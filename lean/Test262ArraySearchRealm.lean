import Test262ArraySearchRead

/-! The observable projection of the pristine realm contains length and
decimal keys. Array and wrapper identities are fresh and inheritable.
A Symbol reserves an unobservable identity slot. The new slot cannot be
named as an object by this grammar. Array writes use ArraySetLength and
array-index rules, other writes require success of ordinary [[Set]]. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SearchScripts
open Objects Values

abbrev Realm := ArrayScripts.Realm
abbrev V := Objects.Value
abbrev State := ArrayScripts.State

def Intrinsic.id : Intrinsic → ObjectId
  | .objectProto => ArrayScripts.objectProto
  | .arrayProto => ArrayScripts.arrayProto
  | .booleanProto => 7
  | .numberProto => 8
  | .stringProto => 9
  | .math => 10
  | .json => 11

def plain : Object := {prototype := some Intrinsic.objectProto.id}

def initial : Realm :=
  let stringProto := plain.put Assign.lengthKey (.data (.primitive (.number .posZero)) false false false)
  { nodes := ArrayScripts.initial.nodes ++ [plain,plain,stringProto,plain,plain]
    extra := {ArrayScripts.initial.extra with wrappers :=
      [(Intrinsic.booleanProto.id,.flag false),(Intrinsic.numberProto.id,.number .posZero),
        (Intrinsic.stringProto.id,.text [])]} }

theorem initial_layout :
    initial.node Intrinsic.booleanProto.id = some plain ∧
    initial.node Intrinsic.numberProto.id = some plain ∧
    initial.node Intrinsic.math.id = some plain ∧
    initial.node Intrinsic.json.id = some plain ∧
    initial.node Intrinsic.stringProto.id =
      some (plain.put Assign.lengthKey (.data (.primitive (.number .posZero)) false false false)) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def proto : V → Option ObjectId
  | .primitive (.flag _) => some Intrinsic.booleanProto.id
  | .primitive (.number _) => some Intrinsic.numberProto.id
  | .primitive (.text _) => some Intrinsic.stringProto.id
  | _ => some Intrinsic.objectProto.id

def remember (s : State) (i : ObjectId) : V → State
  | .primitive datum => {s with wrappers := (i,datum) :: s.wrappers}
  | _ => s

def box : Assign.Boxing State := Assign.freshBox proto remember

def fresh (h : Realm) (o : Object) : V × Realm :=
  let (i,t) := h.allocate o
  (.object i,t)

def literal (h : Realm) (slots : Arrays.Slots) : Option (V × Realm) := do
  let o ← Arrays.literal (some ArrayScripts.arrayProto) slots
  return ArrayScripts.allocate h o

def Term.eval (h : Realm) : Term → Option (V × Realm)
  | .scalar s => do return (.primitive (← s.eval),h)
  | .name id => do return (← ArrayScripts.lookup h id,h)
  | .builtin b => some (.object b.id,h)
  | .box s => do
    let (.normal i,t) ← SearchScripts.box h (.primitive (← s.eval)) | none
    return (.object i,t)
  | .symbol _ =>
    let (i,t) := h.allocate {}
    some (.symbol i,t)
  | .emptyObject => some (fresh h plain)
  | .emptyArray => literal h []

def naturalIndex (x : Number) : Option Nat := do
  let .natural n := ArraySearch.truncate x | none
  guard (n ≤ 2^53 && x.strictEqual (.ofNat n))
  return n

def Property.eval (h : Realm) : Property → Option Key
  | .key k => some k
  | .variableIndex name => do
    let .primitive (.number x) ← ArrayScripts.lookup h name | none
    return Assign.indexKey (← naturalIndex x)

def evalList {α : Type} (ev : Realm → α → Option (V × Realm)) (h : Realm) :
    List α → Option (List V × Realm)
  | [] => some ([],h)
  | x :: rest => do
    let (v,next) ← ev h x
    let (vs,final) ← evalList ev next rest
    return (v :: vs,final)

def elements (h : Realm) : List (Option Term) → Option (Arrays.Slots × Realm)
  | [] => some ([],h)
  | none :: rest => do
    let (vs,t) ← elements h rest
    return (none :: vs,t)
  | some a :: rest => do
    let (v,next) ← a.eval h
    let (vs,t) ← elements next rest
    return (some v :: vs,t)

def fields (h : Realm) (o : Object) : List (Key × Term) → Option (V × Realm)
  | [] => some (fresh h o)
  | (k,a) :: rest => do
    let (v,next) ← a.eval h
    fields next (o.put k (.fresh v)) rest

def Input.eval (h : Realm) : Input → Option (V × Realm)
  | .basic a => a.eval h
  | .array xs => do
    let (vs,t) ← elements h xs
    literal t vs
  | .record entries => fields h plain entries
  | .construct _ terms => do
    let (vs,t) ← evalList Term.eval h terms
    let o ← Arrays.construct (some ArrayScripts.arrayProto) vs
    return ArrayScripts.allocate t o
  | .read base key => do
    let (.object i,t) ← base.eval h | none
    ArrayScripts.read t i (← key.eval t)

def write (h : Realm) (id : ObjectId) (k : Key) (v : V) : Option Realm := do
  if ArrayScripts.isArray h id then ArrayScripts.write h id k v
  else
    let (.normal true,t) ← Objects.set ArrayScripts.noCalls h id k v (.object id) h.nodes.length | none
    return t

end JsProof.Test262.SearchScripts
