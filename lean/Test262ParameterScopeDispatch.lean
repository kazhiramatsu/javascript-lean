import Test262ParameterScopeSyntax

/-!
A projected method receiver at 0, a class holding its prototype at 1,
and the callable identity at 2. A setter receipt is the exact call from
ordinary [[Set]]. The lexical machine consumes its argument at entry.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ParameterScope
open Values Objects

def key (x : String) : Key := .string ((bytes x).map Char.toNat)

structure Ticket where
  callable : ObjectId
  receiver : Objects.Value
  args : List Objects.Value

abbrev Ledger := Option Ticket

def collect : Calls Ledger := fun fn receiver args h =>
  (.normal .undef,{h with extra := some ⟨fn,receiver,args⟩})

def Member.descriptor (enumerable : Bool) : Member → Descriptor
  | .method .. => .data (.object 2) true enumerable true
  | .setter .. => .accessor none (some 2) enumerable true

def host (t : Target) (m : Member) : Object :=
  ({} : Object).put (key m.name) (m.descriptor t.enumerable)

def ctor : Object := {properties := [(key "prototype",.data (.object 0) false false false)]}

def heap (t : Target) (m : Member) : Heap Ledger :=
  ⟨[host t m,ctor,{}],none⟩

def arguments : Option Datum → List Objects.Value
  | none => []
  | some v => [.primitive v]

def Target.ticket (t : Target) (actual : Option Datum) : Option Ticket :=
  match t.member with
  | none => some ⟨2,.undef,arguments actual⟩
  | some (.method ..) => some ⟨2,.object 0,arguments actual⟩
  | some (.setter _) =>
    match actual with
    | none => none
    | some v => some ⟨2,.object 0,[.primitive v]⟩

def Ticket.input (ticket : Ticket) : Option Datum :=
  match ticket.args with
  | [] => some .undef
  | [.primitive v] => some v
  | _ => none

def PrototypeRead (t : Target) (m : Member) : Prop :=
  t.instancePath = true →
    Get collect (heap t m) 1 (key "prototype") (.object 1) 1 (.normal (.object 0),heap t m)

inductive Dispatch (t : Target) : Option Datum → Ticket → Prop where
  | direct : t.member = none →
      Dispatch t actual ⟨2,.undef,arguments actual⟩
  | method {x gen} (m : Member) :
      m = .method x gen → t.member = some m → PrototypeRead t m →
      Get collect (heap t m) 0 (key x) (.object 0) 1 (.normal (.object 2),heap t m) →
      Dispatch t actual ⟨2,.object 0,arguments actual⟩
  | setter {x v} (m : Member) :
      m = .setter x → t.member = some m → PrototypeRead t m →
      Set collect (heap t m) 0 (key x) (.primitive v) (.object 0) 1
        (.normal true,{heap t m with extra := some ⟨2,.object 0,[.primitive v]⟩}) →
      Dispatch t (some v) ⟨2,.object 0,[.primitive v]⟩

theorem host_own (t : Target) (m : Member) :
    (host t m).own (key m.name) = some (m.descriptor t.enumerable) := by
  exact Object.own_put ..

theorem prototype (t : Target) (m : Member) : PrototypeRead t m := by
  intro _
  have node : (heap t m).node 1 = some ctor := rfl
  exact ⟨_,.own node (d := .data (.object 0) false false false) rfl,.data⟩

theorem dispatched {t actual ticket} (ok : Target.ticket t actual = some ticket) :
    Dispatch t actual ticket := by
  unfold Target.ticket at ok
  cases member : t.member with
  | none =>
    rw [member] at ok
    cases ok
    exact .direct member
  | some m =>
    rw [member] at ok
    have node : (heap t m).node 0 = some (host t m) := rfl
    cases m with
    | method x gen =>
      cases ok
      exact .method (.method x gen) rfl member (prototype _ _)
        ⟨_,.own node (host_own _ _),.data⟩
    | setter x =>
      cases actual with
      | none => cases ok
      | some v =>
        cases ok
        exact .setter (.setter x) rfl member (prototype _ _)
          ⟨_,.own node (host_own _ _),.setter⟩

theorem Dispatch.argument {t actual ticket} (ok : Dispatch t actual ticket) :
    ticket.input = some (actual.getD .undef) := by
  cases ok with
  | direct => cases actual <;> rfl
  | method => cases actual <;> rfl
  | setter => rfl
end JsProof.Test262.ParameterScope
