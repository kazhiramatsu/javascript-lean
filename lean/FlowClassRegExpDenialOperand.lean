import FlowClassRegExpDenialSite

/-! A fresh argument allocates a visible object without installing a matcher.
    Require an unused slot and preserve every previous object's contents. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCompileGuard.GuardFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open Flow.Recompile (Same storage)
open StringScripts.StringFlow (V fire fires)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpMatch (Lookup Resolved resolve)
open RegExpMatch.AccessFlow (checked path path_effect resolves)
open RegExpRecompile (Machine methodId initial runtime Expect)
open RegExpRecompile.ChangeFlow (Plan Policy Schedule Session
  read_iff beginScript begin_iff start_again models port respects)
open RegExpCompileAlias.AliasFlow (reserves reserves_iff declared_iff place place_iff placed_iff)
variable {m n t : Machine}

def value : Input → Plan V
  | .primitive v => .done (.primitive v)
  | .symbol k => (RegExpRecompile.ChangeFlow.read (symbolRef k)).bind fun _ =>
      .done (.symbol localId)
  | .fresh a => .read fun m =>
      let (i,h) := m.heap.allocate a.visible
      if (m.slots i).isNone then .write {m with heap := h} (.done (.object i))
      else .blocked "matcher identity already allocated"

theorem value_iff {x v} :
    Runs machine (value x) m v t ↔ operand m x = some (v,t) := by
  cases x with
  | primitive => exact Flow.Effect.Implements.done _
  | symbol k =>
    rw [value,Runs.bind_iff,operand]
    constructor
    · rintro ⟨_,_,first,last⟩
      cases last
      obtain ⟨seen,rfl⟩ := read_iff.mp first
      exact ite_eq_left (checked.mpr seen)
    intro ok
    cases evaluated (x := .symbol k) ok with
    | symbol seen => exact ⟨_,_,read_iff.mpr ⟨seen,rfl⟩,.done⟩
  | fresh a =>
    rw [value,Flow.Linear.runs_iff,effect,operand]
    dsimp only
    cases (m.slots (m.heap.allocate a.visible).1).isNone <;> rfl

theorem operand_iff {x v} : Runs machine (value x) m v t ↔ Operand m x v t := by
  rw [value_iff]
  refine ⟨evaluated,?_⟩
  intro hit
  cases hit with
  | primitive => rfl
  | symbol seen => exact ite_eq_left (checked.mpr seen)
  | fresh alloc _ slot => rw [operand,alloc];dsimp only;rw [slot];rfl

theorem unbranded_argument {x v} (hit : Runs machine (value x) m v t) :
    Objects.RegExpRecompile.require t v = none ∧ t.slots = m.slots ∧
      ∀ i o, m.heap.node i = some o → t.heap.node i = some o :=
  ⟨(operand_iff.mp hit).unbranded,(operand_iff.mp hit).preserves⟩

theorem value_again (eq : Same m n) {x v} (hit : Operand m x v t) :
    ∃ u, Runs machine (value x) n v u ∧ Same t u := by
  cases hit with
  | primitive => exact ⟨_,.done,eq⟩
  | symbol seen =>
    rw [eq.heap] at seen
    exact ⟨_,operand_iff.mpr (.symbol seen),eq⟩
  | fresh alloc empty slot =>
    rw [eq.heap] at alloc empty
    rw [eq.slot] at slot
    exact ⟨_,operand_iff.mpr (.fresh alloc empty slot),rfl,eq.slot⟩

end JsProof.Test262.RegExpCompileGuard.GuardFlow
