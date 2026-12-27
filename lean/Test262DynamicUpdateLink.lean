import Test262DynamicUpdateCapture

/-!
Link each independently requested module in its own environment. The dependency order must consist of that single module, and its namespace must be non-thenable. The generic observation theorem reads a live binding on both sides of a successful captured write.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicUpdate
open Values
open ModuleLive
open DynamicArgument (guard_ok)
open Objects.Assign (bind_some_iff)

def single (u : UnitSource) : Graph → Bool
  | [one] => decide (one.name = u.name ∧ one.code = u.code)
  | _ => false

theorem singleton {u graph} (ok : single u graph = true) : graph = [u] := by
  match graph with
  | [] | _::_::_ => cases ok
  | [one] =>
    cases one
    cases u
    rw [single] at ok
    obtain ⟨eq,body⟩ := of_decide_eq_true ok
    dsimp only at eq body
    rw [eq,body]

def link (u : UnitSource) : Option Env := do
  let db := database [u]
  guard (Modules.admissible (record u.code))
  let .ready ← Modules.link db u.name | none
  let env ← instantiate db [u]
  let sorted ← plan [u] u.name
  guard (single u sorted)
  guard (decide (ModuleLive.lookup db u.name "then" = some .absent))
  guard (decide (ModuleLive.get env ⟨u.name,namespaceKey⟩ = some (.value (.space u.name))))
  return env

structure Linked (u : UnitSource) (env : Env) : Prop where
  bindings : Modules.admissible (record u.code) = true
  linked : Modules.Links (database [u]) u.name .ready
  instantiated : instantiate (database [u]) [u] = some env
  dependencies : Orders [u] [] [.visit u.name] [u]
  order : exactOrder [u] [u] = true
  nonThenable : ModuleLive.lookup (database [u]) u.name "then" = some .absent
  namespaceObject : ModuleLive.get env ⟨u.name,namespaceKey⟩ = some (.value (.space u.name))

theorem linked {u env} (ok : link u = some env) : Linked u env := by
  unfold link at ok
  dsimp only at ok
  obtain ⟨_,valid,ok⟩ := bind_some_iff.mp ok
  obtain ⟨status,ready,ok⟩ := bind_some_iff.mp ok
  cases status with
  | invalid | missing | ambiguous => cases ok
  | ready =>
    obtain ⟨_,start,ok⟩ := bind_some_iff.mp ok
    obtain ⟨sorted,steps,ok⟩ := bind_some_iff.mp ok
    obtain ⟨_,same,ok⟩ := bind_some_iff.mp ok
    obtain ⟨_,noThen,ok⟩ := bind_some_iff.mp ok
    obtain ⟨_,ns,ok⟩ := bind_some_iff.mp ok
    cases ok
    have eq := singleton (guard_ok same)
    rw [eq] at steps
    exact ⟨guard_ok valid,Modules.link_sound ready,start,(plan_ok steps).1,(plan_ok steps).2,
      of_decide_eq_true (guard_ok noThen),of_decide_eq_true (guard_ok ns)⟩

theorem read_direct {db owner k target env writable current}
    (loc : ModuleLive.lookup db owner k = some (.found target))
    (state : slot target env = some (.direct writable (some current))) :
    member db env k (.space owner) = some (.value current) := by
  rw [member,readExport,loc,Option.bind_eq_bind,Option.bind_some]
  dsimp only
  rw [localRead,state]
  rfl

theorem observed {db owner k p env old}
    (loc : ModuleLive.lookup db owner k = some (.found (Installed.fn p).target))
    (initial : slot p.fn.target env = some (.direct true (some (.scalar old)))) (arg : Datum) :
    member db env k (.space owner) = some (.value (.scalar old)) ∧
    Updated p env arg (replace p env arg) ∧
    member db (replace p env arg) k (.space owner) = some (.value (.scalar arg)) :=
  ⟨read_direct loc initial,changed initial arg,read_direct loc (here _ _ _)⟩

structure Provider where
  name : String
  property : String
  parameter : String
  field : String
  initial : Datum
  path : Text
  deriving Repr

structure Consumer where
  name : String
  alias : String
  property : String
  argument : Datum
  exported : Datum
  deriving Repr

def defaultKey (name : String) : Location := ⟨name,"*default*"⟩

-- Project only the anonymous function creation site and declaration.
-- During the actual call, the site maps to Provider.path via the
-- specialized import rule instead of evaluating a primitive-only body.
def Provider.code (p : Provider) : UnitSource :=
  ⟨p.name,[.empty,
    .declaration "*default*" (.definition "default" (.ordinary (.basic .undef)) true),
    .publish "*default*" "default",
    .declaration p.field (.variable (some (.literal p.initial))),
    .publish p.field p.field]⟩

def Consumer.code (c : Consumer) : UnitSource :=
  ⟨c.name,[.declaration c.alias (.variable none),.empty,
    .declaration "*default*" (.lexical false (.literal c.exported)),
    .publish "*default*" "default"]⟩

def Provider.db (p : Provider) := database [p.code]
def Consumer.db (c : Consumer) := database [c.code]
def Provider.address (p : Provider) : Location := ⟨p.name,p.field⟩
def Provider.handle (p : Provider) : V :=
  .callable (defaultKey p.name) "default" (.ordinary (.basic .undef))

end JsProof.Test262.DynamicUpdate
