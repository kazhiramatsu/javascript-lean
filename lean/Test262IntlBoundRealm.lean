import ObjectIntlBound
import ObjectGlobalVar
import Test262IntrinsicOwnMaterialize

/-!
Observable part of a fresh realm. The nodes are Object.prototype,
Function.prototype, the global, Intl, the service, its prototype, and
the intrinsic getter. Only the selected accessor and the path to it
are needed. Construction assumes successful default initialization.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
namespace JsProof.Test262.IntlBound
open Objects Objects.Intl.Bound
open GeneratorMeta (V key ascii str flag)

inductive Form where
  | descriptor | instance
  deriving Repr, Lean.ToExpr

structure Program where
  service : Service
  form : Form
  deriving Repr, Lean.ToExpr

def alias : Service → String
  | .collator => "compareFn"
  | .date | .number => "formatFn"

def Form.fn : Form → ObjectId
  | .descriptor => 6
  | .instance => 8

def plain : Object := {prototype := some 0}
def method : Object := {prototype := some 1}

def global := plain.put (key "Intl") (.data (.object 3) true false true)
def intl (s : Service) := plain.put (key s.name) (.data (.object 4) true false true)
def constructor := method.put (key "prototype") (.data (.object 5) false false false)
def field := Descriptor.accessor (some 6) none false true
def holder (s : Service) := plain.put (key s.key) field

def initial (s : Service) : State :=
  ⟨[{},plain,global,intl s,constructor,holder s,method],{}⟩

def declared (s : Service) :=
  (initial s).setNode 2 (global.put (key (alias s)) (TopLevel.varProperty .undef))

def snapshot (s : Service) :=
  ((declared s).allocate (IntrinsicOwn.materialize 0 field)).2

def constructed (s : Service) := (create s 5 (declared s)).2
def fetched (s : Service) := (remember s 1 7 (constructed s)).2

def Program.loaded (p : Program) :=
  match p.form with
  | .descriptor => snapshot p.service
  | .instance => fetched p.service

def Program.result (p : Program) :=
  p.loaded.setNode 2 ((global.put (key (alias p.service)) (TopLevel.varProperty .undef)).put
    (key (alias p.service)) (TopLevel.varProperty (.object p.form.fn)))

structure Resolved (s : Service) (strict : Bool) : Prop where
  variableSlot : GlobalVar.Introduced 2 strict (initial s) (key (alias s)) (declared s)
  root : IntrinsicOwn.Reads (declared s) 2 (key "Intl") (.object 3)
  service : IntrinsicOwn.Reads (declared s) 3 (key s.name) (.object 4)
  prototype : IntrinsicOwn.Reads (declared s) 4 (key "prototype") (.object 5)
  accessor : (declared s).node 5 = some (holder s) ∧ (holder s).own (key s.key) = some field

theorem resolved (s : Service) (strict : Bool) : Resolved s strict := by
  refine ⟨GlobalVar.introduced ?_ strict,?_,?_,?_,rfl,Object.own_put ..⟩
  · cases s <;> rfl
  · refine IntrinsicOwn.reads (o := global.put (key (alias s)) (TopLevel.varProperty .undef))
      (w := true) (e := false) (c := true) rfl ?_
    cases s <;> rfl
  · exact IntrinsicOwn.reads (o := intl s) (w := true) (e := false) (c := true) rfl
      (Object.own_put ..)
  · exact IntrinsicOwn.reads (o := constructor) (w := false) (e := false) (c := false)
      rfl (Object.own_put ..)

structure Inspected (s : Service) : Prop where
  returned : IntrinsicOwn.getOwnDescriptor (declared s) 5 0 (key s.key) =
    some (.normal (.object 7),snapshot s)
  fresh : IntrinsicOwn.Fresh (declared s) (snapshot s) 0 7 field
  read : IntrinsicOwn.Reads (snapshot s) 7 IntrinsicOwn.Part.getter.key (.object 6)

theorem inspected (s : Service) : Inspected s := by
  have fresh := IntrinsicOwn.created (declared s) 0 field
  refine ⟨?_,fresh,fresh.read (f := .getter) rfl⟩
  cases s <;> rfl

/-- The two Get operations use the original receiver, not its prototype. -/
def calls (s : Service) (legacy : Bool) (fallback : Fallback) : Calls Data :=
  fun i this _ h => if i = 6 then getter s 1 legacy fallback this h else (.typeError,h)

def Access (s : Service) (h t : State) : Prop :=
  ∀ legacy fallback, Get (calls s legacy fallback) h 7 (key s.key) (.object 7) 2
    (.normal (.object 8),t)

theorem access {s : Service} {h t : State}
    (receiver : h.node 7 = some {prototype := some 5})
    (parent : h.node 5 = some (holder s))
    (exec : ∀ legacy fallback,
      getter s 1 legacy fallback (.object 7) h = (.normal (.object 8),t)) :
    Access s h t := by
  intro legacy fallback
  refine ⟨_,Search.parent receiver rfl rfl (Search.own parent (Object.own_put ..)),?_⟩
  rw [← exec legacy fallback]
  exact Objects.Read.getter

structure Obtained (s : Service) : Prop where
  initialized : create s 5 (declared s) = (7,constructed s)
  valid : (constructed s).extra.instances 7 = some ⟨s,none⟩
  fresh : (constructed s).node 8 = none
  firstRead : Access s (constructed s) (fetched s)
  captured : (fetched s).extra.captures 8 = some (s,7)
  secondRead : Access s (fetched s) (fetched s)

theorem obtained (s : Service) : Obtained s := by
  have hit : (constructed s).extra.instances 7 = some ⟨s,none⟩ := (created s 5 (declared s)).2.2
  obtain ⟨fresh,_,slot,capture,_⟩ := remembered s 1 7 (constructed s)
  exact ⟨rfl,hit,fresh,access rfl rfl (first hit 1),capture,access rfl rfl (reused slot 1)⟩

def Program.Evaluated (p : Program) :=
  match p.form with
  | .descriptor => Inspected p.service
  | .instance => Obtained p.service

theorem evaluated (p : Program) : p.Evaluated := by
  unfold Program.Evaluated
  cases p.form
  · exact inspected p.service
  · exact obtained p.service

theorem stored (p : Program) (strict : Bool) (call : Calls Data) :
    GlobalVar.Placed 2 call strict p.loaded (key (alias p.service))
      (.object p.form.fn) p.result := by
  apply GlobalVar.placed call _ strict
  rcases p with ⟨s,form⟩
  cases s <;> cases form <;> rfl

end JsProof.Test262.IntlBound
