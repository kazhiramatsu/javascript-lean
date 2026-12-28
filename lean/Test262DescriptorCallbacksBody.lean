import Test262DescriptorRecovery
import Test262ArgumentsState

/-! The only callable values introduced by these scripts are ordinary
closures. A getter receives this and no arguments. A setter receives
this and exactly one supplied argument. Writes are to declared script
bindings, and the return expression sees all preceding effects. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorCallbacks
open Objects
open DescriptorScripts (Store State V Scalar)

inductive Term where
  | scalar (s : Scalar)
  | name (x : String)
  | receiver
  deriving Repr, Lean.ToExpr

structure Method where
  params : List String
  writes : List (String × Term)
  result : Term
  deriving Repr, Lean.ToExpr

abbrev Methods := List (ObjectId × Method)

structure World where
  heap : Store
  methods : Methods

def lookup (h : Store) (params : List String) (args : List V) (x : String) :=
  DescriptorScripts.lookup (ArgumentScripts.parameters h params args) x

theorem first_two (h : Store) (x y : String) (apart : x ≠ y) (v : V) :
    lookup h [x,y] [v] x = some v ∧ lookup h [x,y] [v] y = some .undef := by
  change List.lookup x ((y,Objects.Value.undef)::(x,v)::h.extra.locals) = some v ∧
    (((y,Objects.Value.undef)::(x,v)::h.extra.locals).lookup y = some .undef)
  constructor
  · change List.lookup x ((y,Objects.Value.undef)::(x,v)::h.extra.locals) = some v
    rw [List.lookup_cons,show (x == y) = false from decide_eq_false apart]
    dsimp only
    rw [List.lookup_cons,show (x == x) = true from decide_eq_true rfl]
  · rw [List.lookup_cons,show (y == y) = true from decide_eq_true rfl]

theorem missing (h : Store) (x : String) : lookup h [x] [] x = some .undef := by
  change List.lookup x ((x,Objects.Value.undef)::h.extra.locals) = some .undef
  rw [List.lookup_cons,show (x == x) = true from decide_eq_true rfl]

def read (h : Store) (this : V) (params : List String) (args : List V) : Term → Option V
  | .scalar s => DescriptorScripts.scalarValue s
  | .receiver => some this
  | .name x => lookup h params args x

def write (this : V) (params : List String) (args : List V) (h : Store) :
    List (String × Term) → Option Store
  | [] => some h
  | (x,e)::xs => do
    guard (!params.contains x && (DescriptorScripts.lookup h x).isSome)
    let v ← read h this params args e
    write this params args (DescriptorScripts.bindName h x v) xs

inductive Written (this : V) (params : List String) (args : List V) :
    Store → List (String × Term) → Store → Prop where
  | nil : Written this params args h [] h
  | step : (!params.contains x && (DescriptorScripts.lookup h x).isSome) = true →
      read h this params args e = some v →
      Written this params args (DescriptorScripts.bindName h x v) xs t →
      Written this params args h ((x,e)::xs) t

theorem written {this : V} {params : List String} {args : List V}
    {h t : Store} {xs : List (String × Term)} (ok : write this params args h xs = some t) :
    Written this params args h xs t := by
  induction xs generalizing h with
  | nil => cases ok;exact .nil
  | cons pair xs ih =>
    obtain ⟨x,e⟩ := pair
    obtain ⟨allowed,more⟩ := DescriptorScripts.guard_then.mp ok
    obtain ⟨v,value,rest⟩ := Assign.bind_some_iff.mp more
    exact .step allowed value (ih rest)

def invoke (fs : Methods) (fn : ObjectId) (this : V) (args : List V) (h : Store) :
    Option (V × Store) := do
  let method ← fs.lookup fn
  let t ← write this method.params args h method.writes
  return (← read t this method.params args method.result,t)

def calls (fs : Methods) : Calls State := fun fn this args h =>
  match invoke fs fn this args h with
  | some (v,t) => (.normal v,t)
  | none => (.typeError,{h with extra := {h.extra with invalid := true}})

theorem invoked {fs : Methods} {fn : ObjectId} {this v : V} {args : List V} {h t : Store}
    (ok : calls fs fn this args h = (.normal v,t)) :
    ∃ m, fs.lookup fn = some m ∧ Written this m.params args h m.writes t ∧
      read t this m.params args m.result = some v := by
  unfold calls at ok
  cases ran : invoke fs fn this args h with
  | none => rw [ran] at ok;cases ok
  | some pair =>
    obtain ⟨value,s⟩ := pair
    rw [ran] at ok
    cases ok
    obtain ⟨m,known,more⟩ := Assign.bind_some_iff.mp ran
    obtain ⟨u,writes,last⟩ := Assign.bind_some_iff.mp more
    obtain ⟨result,ret,eq⟩ := Assign.bind_some_iff.mp last
    cases eq
    exact ⟨m,known,written writes,ret⟩

end JsProof.Test262.DescriptorCallbacks
