import Test262CopyRead

/-! Ordinary record realm with separate object, callable and symbol
identities. A getter can mutate another record, log its execution or
increment the counter. A getter on the output literal is installed
without running it. Unsupported mutations never produce a pass. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.CopyScripts
open Values Objects

structure Locals where
  vars : List (String × ObjectId) := []
  functions : List (ObjectId × Getter) := []
  labels : List (SymbolId × Text) := []
  symbol : Option SymbolId := none
  count : Option Nat := none
  flag : Option Bool := none
  log : Option (List V) := none
  traces : List (List Assign.Event) := []

abbrev Realm := Heap Locals

def initial : Realm := ⟨[],{}⟩

private def find {A B : Type} [DecidableEq A] (k : A) : List (A × B) → Option B
  | [] => none
  | (key,v) :: tail => if k = key then some v else find k tail

def Realm.lookup (h : Realm) (id : String) := find id h.extra.vars
def Realm.label (h : Realm) (id : SymbolId) := find id h.extra.labels
def Realm.functionAt (h : Realm) (id : ObjectId) := find id h.extra.functions

def modify (h : Realm) (f : Locals → Locals) : Realm := {h with extra := f h.extra}

def remember (h : Realm) (name : String) (id : ObjectId) :=
  modify h (fun l => {l with vars := (name,id) :: l.vars})

theorem lookup_remember (h : Realm) (name : String) (id : ObjectId) :
    (remember h name id).lookup name = some id := by
  simp only [Realm.lookup,remember,modify,find,ite_true]

def num (n : Nat) : V := .primitive (.number (.ofNat n))

def Literal.eval : Literal → V
  | .integer n => num n
  | .negativeZero => .primitive (.number .negZero)
  | .text s => .primitive (.text s)
  | .flag b => .primitive (.flag b)
  | .null => .primitive .null
  | .undef => .undef

def fresh (h : Realm) (label : Text) : SymbolId × Realm :=
  let id := h.extra.labels.length
  (id,modify h (fun l => {l with labels := (id,label) :: l.labels}))

theorem symbol_label (h : Realm) (label : Text) :
    (fresh h label).2.label (fresh h label).1 = some label := by
  simp only [fresh,Realm.label,modify,find,ite_true]

theorem symbols_distinct (h : Realm) (x y : Text) :
    (fresh h x).1 ≠ (fresh (fresh h x).2 y).1 := Nat.ne_of_lt (Nat.lt_succ_self _)

def Input.eval (h : Realm) : Input → Option (V × Realm)
  | .constant lit => some (lit.eval,h)
  | .ref name => do return (.object (← h.lookup name),h)
  | .symbol label =>
    let (i,t) := CopyScripts.fresh h label
    some (.symbol i,t)

def Name.eval (h : Realm) : Name → Option (Key × Realm)
  | .text s => some (.string s,h)
  | .namedSymbol => do return (.symbol (← h.extra.symbol),h)
  | .fresh label =>
    let (i,t) := CopyScripts.fresh h label
    some (.symbol i,t)

-- The closed grammar never installs a setter. The dummy operation has
-- no successful outcome even if given an out-of-fragment accessor.
private def noSetter : Calls Locals := fun _ _ _ h => (.typeError,h)

def write (h : Realm) (i : ObjectId) (k : Key) (v : V) : Option Realm := do
  let (.normal true,t) ← set noSetter h i k v (.object i) h.nodes.length | none
  return t

private def changes (i : ObjectId) (h : Realm) : List (Text × Literal) → Option Realm
  | [] => some h
  | (name,lit) :: tail => do
    let t ← write h i (.string name) lit.eval
    changes i t tail

def Getter.run (h : Realm) : Getter → Option (V × Realm)
  | .read lit => some (lit.eval,h)
  | .count => do
    let n ← h.extra.count
    guard (n < 9007199254740991)
    return (num (n+1),modify h (fun l => {l with count := some (n+1)}))
  | .mark => do
    guard h.extra.flag.isSome
    return (.undef,modify h (fun l => {l with flag := some true}))
  | .push lit => do
    let log ← h.extra.log
    return (.undef,modify h (fun l => {l with log := some (log ++ [lit.eval])}))
  | .change name erase updates => do
    let i ← h.lookup name
    let (.normal true,t) ← Properties.delete h i (.string erase) | none
    return (.undef,← changes i t updates)

def callbacks : Calls Locals := fun id _ args h =>
  match args,(Realm.functionAt h id).bind (Getter.run h) with
  | [],some (v,next) => (.normal v,next)
  | _,_ => (.typeError,h)

def methods := Assign.ordinary callbacks

theorem called_getter {h t : Realm} {id : ObjectId} {fn : Getter} {value : V}
    (found : h.functionAt id = some fn) (ran : fn.run h = some (value,t)) (receiver : V) :
    callbacks id receiver [] h = (.normal value,t) := by
  simp only [callbacks,found,Option.bind,ran]

def install (h : Realm) (fn : Getter) : ObjectId × Realm :=
  let (id,more) := h.allocate {}
  (id,modify more (fun l => {l with functions := (id,fn) :: l.functions}))

theorem installed (h : Realm) (fn : Getter) :
    (install h fn).2.functionAt (install h fn).1 = some fn := by
  simp only [install,modify,Realm.functionAt,find,ite_true]

def Property.eval (h : Realm) (p : Property) : Option (Descriptor × Realm) :=
  match p.member with
  | .data x => do
    let (v,next) ← x.eval h
    return (.data v p.writable p.enumerable p.configurable,next)
  | .accessor fn =>
    let (id,next) := install h fn
    some (.accessor (some id) none p.enumerable p.configurable,next)

end JsProof.Test262.CopyScripts
