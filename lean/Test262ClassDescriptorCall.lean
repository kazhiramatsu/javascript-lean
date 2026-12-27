import Test262ClassDescriptorInstall

/-!
The closed grammar admits one parent class. Function identity chooses
the lexical home object. The parent's dispatch still receives the actual
receiver. A missing implementation cannot yield a successful call.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassDescriptor
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open ClassShape (Name)
open ClassStatic (Kind)
open IntrinsicOwn (Part)
open CompoundAccess (plain constant)
open JsProof.Test262.Runtime (Lexeme)

def invoke (call : Calls State) (h : World) (fn self : V) : Option (Outcome State V) :=
  match fn with
  | .object id => some (call id self [] h)
  | _ => none

def fromParent (call : Calls State) (h : World) (home : ObjectId) (self : V)
    (n : Nat) (method : Bool) : Option (Outcome State V) :=
  let ops := {plain with calls := call}
  if method then SuperRef.call ops home (constant self) (constant (num n)) (invoke call) h
  else SuperRef.evaluate ops home (constant self) (constant (num n)) h

def execute (call : Calls State) (x : Closure) (self : V) (args : List V) (h : World) :
    Option (Outcome State V) := do
  match x.body,args,self with
  | .simple code,_,_ => return ClassShape.execute code args h
  | .cellRead,[],.object id => get plain.calls h id (key "_x") self h.nodes.length
  | .cellWrite,[v],.object id => return (.normal .undef,← ClassDefault.putField h id "_x" v)
  | .inheritAt n method,[],_ => fromParent call h x.fn.home self n method
  | _,_,_ => none

def Scope.dispatch (s : Scope) : Nat → Calls State
  | 0 => fun _ _ _ h => (.throwValue .undef,h)
  | n+1 => fun id self args h =>
    match s.resolve id with
    | none => (.throwValue .undef,h)
    | some x => (execute (s.dispatch n) x self args h).getD (.throwValue .undef,h)

def Scope.calls (s : Scope) := s.dispatch 2

variable {h t : World} {s : Scope} {v w self : V} {id home n : Nat} {fn : ClassShape.Function}
  {call : Calls State} {args : List V}

theorem dispatched (ok : s.dispatch (n+1) id self args h = (.normal v,t)) :
    ∃ x, s.resolve id = some x ∧ execute (s.dispatch n) x self args h = some (.normal v,t) := by
  rw [Scope.dispatch] at ok
  dsimp only at ok
  cases found : s.resolve id with
  | none => rw [found] at ok; cases ok
  | some x =>
    rw [found] at ok
    dsimp only at ok
    cases ran : execute (s.dispatch n) x self args h with
    | none => rw [ran] at ok; cases ok
    | some pair => rw [ran] at ok; exact ⟨_,rfl,ran.trans (congrArg some ok)⟩

theorem cell_setter (ok : execute call ⟨fn,.cellWrite⟩ (.object id) [v] h = some (.normal w,t)) :
    w = .undef ∧
    Objects.Set plain.calls h id (key "_x") v (.object id) h.nodes.length (.normal true,t) := by
  obtain ⟨_,wrote,done⟩ := unpack ok
  cases done
  exact ⟨rfl,ClassDefault.field_iff.mp wrote⟩

theorem cell_getter (ok : execute call ⟨fn,.cellRead⟩ (.object id) [] h = some (.normal v,t)) :
    Get plain.calls h id (key "_x") (.object id) h.nodes.length (.normal v,t) :=
  get_iff.mpr ok

def ParentValue (call : Calls State) (h : World) (home : ObjectId) (self : V)
    (n : Nat) (v : V) (t : World) :=
  ∃ ref loc, SuperRef.resolve home (constant self) (constant (num n)) h = some (.normal ref,h) ∧
    ref.receiver = self ∧
    SuperRef.read {plain with calls := call} h ref = some (.normal (loc,v),t) ∧
    loc.receiver = self

theorem constant_ok (ok : constant v h = some (.normal w,t)) : w = v ∧ t = h := by
  cases ok
  exact ⟨rfl,rfl⟩

theorem super_receiver
    (ok : fromParent call h home self n true = some (.normal v,t)) :
    ∃ id u, ParentValue call h home self n (.object id) u ∧ call id self [] u = (.normal v,t) := by
  let ops := {plain with calls := call}
  change SuperRef.call ops home (constant self) (constant (num n)) (invoke call) h = _ at ok
  obtain ⟨⟨result,u⟩,lookup,ok⟩ := unpack ok
  cases result with
  | normal ref =>
    obtain ⟨w,_,got,expression,_⟩ := SuperRef.resolved.mp lookup
    obtain ⟨owned,toHeap⟩ := constant_ok got
    subst w
    have heap := (constant_ok expression).2
    subst u
    change Objects.Compound.chain (SuperRef.read ops h ref)
      (fun result u => invoke call u result.2 result.1.receiver) = some (.normal v,t) at ok
    obtain ⟨⟨read,t'⟩,seen,done⟩ := unpack ok
    cases read with
    | normal result =>
      obtain ⟨loc,fn⟩ := result
      have keep := (SuperRef.receiver_kept seen).1.trans owned
      cases fn with
      | object id =>
        change invoke call t' (.object id) loc.receiver = some (.normal v,t) at done
        rw [keep] at done
        exact ⟨id,t',⟨_,_,lookup,owned,seen,keep⟩,Option.some.inj done⟩
      | _ => cases done
    | _ => cases done
  | _ => cases ok

def Class.ctor (cell : Bool) : ClassDefault.Body :=
  if cell then .field "_x" else .empty

def Class.make (c : Class) (h : World) (args : List V) :=
  match c.parent with
  | none => ClassDefault.base (ctor c.cell) h args c.layout.ctor
  | some (parent,cell) =>
    ClassDefault.defaultBuild c.layout.ctor parent (ClassDefault.base (ctor cell)) h
      args c.layout.ctor

def Created (c : Class) (h : World) (args : List V) (id : ObjectId) (t : World) :=
  match c.parent with
  | none => ClassDefault.Built (Class.ctor c.cell) h args c.layout.ctor id t
  | some (parent,cell) =>
    ClassDefault.Delivered c.layout.ctor parent (ClassDefault.base (Class.ctor cell))
      .default h args c.layout.ctor id t

theorem created_iff {c : Class} :
    c.make h args = some (id,t) ↔ Created c h args id t := by
  unfold Class.make Created
  cases c.parent with
  | none => exact ClassDefault.built_iff
  | some pair => cases pair; exact ClassDefault.default_iff
end JsProof.Test262.ClassDescriptor
