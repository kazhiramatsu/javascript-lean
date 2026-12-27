import Test262DynamicOptionForm

/-!
Source terms produce requests through the ordinary conversion, Get and enumerable-entry machine. Each issued request adds one capability and one host event to every initial store. Check observable synchronous effects before entering the module graph.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicOption.Load
open Values
open Objects.Assign (bind_some_iff)
open Modules (File Format)

abbrev Attributes := List (Text × Text)

def expected : Format → Attributes
  | .javascript => []
  | .json => [(ascii "type",ascii "json")]

def issue (c : Call) (name : Text) (attrs : Attributes) (effects : Log) : Bool :=
  decide (c.evaluate = some (.request name attrs,effects))

structure Issued (c : Call) (name : Text) (attrs : Attributes) (effects : Log) : Prop where
  operation : Applied c (.request name attrs,effects)
  effectsKept : ∀ s : Interrupt.Store,
    Interrupt.continueWith s c.specifier (.ok c.options) =
      some (.normal (.request name attrs),
        {s with fresh := s.fresh + 1, calls := s.calls ++ [(name,attrs)]})

theorem issued {c name attrs effects} (ok : issue c name attrs effects = true) :
    Issued c name attrs effects := by
  have step : c.evaluate = some (.request name attrs,effects) := of_decide_eq_true ok
  exact ⟨evaluated.mp step,fun _ => Interrupt.sent step⟩

def Form.additional (name : Text) (kind : Format) : Form → Bool
  | .both path _ => issue (second path) name (expected kind) []
  | _ => true

def Form.More (name : Text) (kind : Format) : Form → Prop
  | .both path _ => Issued (second path) name (expected kind) []
  | _ => True

theorem additional_issued {f name kind} (ok : Form.additional name kind f = true) :
    Form.More name kind f := by
  cases f <;> first | exact True.intro | exact issued ok

def launch (dep : File) (kind : Format) (p : Program) : Bool :=
  match p.first with
  | none => false
  | some c =>
    issue c (ascii dep.name) (expected kind) p.form.log &&
      p.form.additional (ascii dep.name) kind && p.form.sync p.form.log

structure Launched (dep : File) (kind : Format) (p : Program) : Prop where
  start : ∃ c, p.first = some c ∧ Issued c (ascii dep.name) (expected kind) p.form.log
  other : p.form.More (ascii dep.name) kind
  immediate : p.form.sync p.form.log = true

theorem launched {dep kind p} (ok : launch dep kind p = true) : Launched dep kind p := by
  rw [launch] at ok
  split at ok
  next => cases ok
  next c first =>
    rw [Bool.and_eq_true,Bool.and_eq_true] at ok
    exact ⟨⟨c,first,issued ok.1.1⟩,additional_issued ok.1.2,ok.2⟩

theorem paired_request {dep kind a b n m}
    (ok : Launched dep kind ⟨.both b m,a,n⟩) :
    a = ascii dep.name ∧ b = ascii dep.name ∧ kind = .javascript := by
  obtain ⟨⟨c,hc,h⟩,other,_⟩ := ok
  have first : some (Call.mk (.text a) .plain) = some c := hc
  cases Option.some.inj first
  have left := (both_empty a).1.symm.trans (evaluated.mpr h.operation)
  have step : Issued (second b) (ascii dep.name) (expected kind) [] := other
  have right := (both_empty b).2.symm.trans (evaluated.mpr step.operation)
  have a' := (Action.request.inj (Prod.mk.inj (Option.some.inj left)).1)
  have b' := (Action.request.inj (Prod.mk.inj (Option.some.inj right)).1)
  refine ⟨a'.1,b'.1,?_⟩
  have empty := a'.2
  cases kind with
  | javascript => rfl
  | json => cases empty

theorem logged_once {dep kind count key a n}
    (ok : Launched dep kind ⟨.logging count key,a,n⟩) :
    kind = .json ∧ Harness.same (.number (.ofNat 1)) (.number (.ofNat count)) = true ∧
      ascii "type" = key := by
  obtain ⟨⟨c,hc,h⟩,_,sync⟩ := ok
  have first : some (Call.mk (.text a) (.proxy .json)) = some c := hc
  cases Option.some.inj first
  have left := (read_once a).symm.trans (evaluated.mpr h.operation)
  change (Harness.same (.number (.ofNat 1)) (.number (.ofNat count)) &&
    decide (some (ascii "type") = some key)) = true at sync
  rw [Bool.and_eq_true] at sync
  refine ⟨?_,sync.1,Option.some.inj (of_decide_eq_true sync.2)⟩
  have attrs := (Action.request.inj (Prod.mk.inj (Option.some.inj left)).1).2
  cases kind with
  | javascript => cases attrs
  | json => rfl

end JsProof.Test262.DynamicOption.Load
