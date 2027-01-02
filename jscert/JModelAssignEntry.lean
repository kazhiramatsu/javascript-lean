import JModelAssignOrdinary

/-! Resolve a field key before its payload. A fresh symbol and a fresh
accessor consume different identity spaces. An accessor body is stored
for later dispatch and never run while constructing the literal. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.AssignVM
open Objects (Heap ObjectId Key Descriptor)
open Test262.Assignments (Locals Realm V)
open Flow (Runs)
open Flow.Linear (machine effect runs_iff sequence fetch insist)
open Flow.Linear.Commands (receipt exact_run)
open Flow.Linear.Gate (receiving)
open Flow.Linear.Query (Reads)
variable {h t u : Realm} {i : ObjectId} {k : Key} {v : V}

open Test262.Assignments (Atom Name Member Entry Callback plain defineFresh)
open Values (Text)

def symbol (text : Text) : Code Objects.SymbolId :=
  .read fun h =>
    let i := h.extra.symbols.length
    .write {h with extra := {h.extra with symbols := (i,text)::h.extra.symbols}} (.done i)

def atom : Atom → Code V
  | .constant v => .done (.primitive v)
  | .named x => .read fun h => fetch (h.load x) .done
  | .symbol label => (symbol (label.getD [])).bind fun i => .done (.symbol i)

def key : Name → Code Key
  | .string s => if s = Test262.Assignments.ascii "__proto__" then .blocked "prototype" else .done (.string s)
  | .symbol x => .read fun h =>
    match h.load x with
    | some (.symbol i) => .done (.symbol i)
    | _ => .blocked "not a symbol"
  | .fresh => (symbol []).bind fun i => .done (.symbol i)

theorem atom_effect (x h) : effect (atom x) h = Atom.eval h x := by
  cases x with
  | named n => rw [atom,effect,Atom.eval]; cases (Realm.load h n) <;> rfl
  | _ => rfl

theorem key_effect (x h) : effect (key x) h = Name.eval h x := by
  cases x with
  | string s =>
    rw [key,Name.eval]
    by_cases eq : s = Test262.Assignments.ascii "__proto__"
    · rw [ite_eq_left eq,ite_eq_left eq]; rfl
    · rw [ite_eq_right eq,ite_eq_right eq]; rfl
  | symbol n =>
    rw [key,effect,Name.eval]
    cases (Realm.load h n) with
    | none => rfl
    | some v => cases v <;> rfl
  | fresh => rfl

def closure (body : Callback) (getter e c : Bool) : Code Descriptor :=
  .read fun h =>
    let (id,t) := h.allocate {}
    .write t <| .read fun u =>
      .write {u with extra := {u.extra with functions := (id,body)::u.extra.functions}}
        (.done (if getter then .accessor (some id) none e c else .accessor none (some id) e c))

def payload (e c : Bool) : Member → Code Descriptor
  | .data x w => (atom x).bind fun v => .done (.data v w e c)
  | .setThrows => closure .raise false e c
  | .getThrows => closure .raise true e c
  | .getEmpty => closure .empty true e c
  | .setVar name throws => closure (.save name throws) false e c
  | .getLog text => closure (.append text) true e c

def field (x : Entry) : Code (Key × Descriptor) :=
  (key x.key).bind fun k =>
    (payload x.enumerable x.configurable x.member).bind fun d => .done (k,d)

def pair {A B S : Type} (data : A × B × S) : (A × B) × S :=
  ((data.1,data.2.1),data.2.2)

theorem field_effect (entry h) :
    effect (field entry) h = (Entry.eval h entry).map pair := by
  rw [field,sequence,key_effect,Entry.eval]
  cases Name.eval h entry.key with
  | none => rfl
  | some p =>
    obtain ⟨k,t⟩ := p
    cases entry.member with
    | data x w =>
      dsimp only [Option.bind_some,Option.bind_eq_bind,payload]
      rw [sequence,sequence,atom_effect]
      cases Atom.eval t x <;> rfl
    | _ => rfl

end JsProof.JSCert.Registered.AssignVM
