import JModelArrayCoercionStore

/-!
A preliminary index write is sequenced before allocating the methods
and their receiver. The log starts empty only after all three slots
are fixed. A later length write or Array allocation starts there.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayConversionVM
open Objects Test262
open Test262.ArrayCoercion (Memory Site Body Methods Goal Launch Trial ordinary src arrayProto
  addMethod make First Built Ready)
open Flow.Linear (Code effect machine fetch)
open Flow (Runs)
open Assign (lengthKey indexKey)
open Conversion (valueOfKey toStringKey)
variable {h t u : Memory} {i : ObjectId} {site : Site} {x : Trial} {g : Goal}

def alloc (o : Object) : Code Memory ObjectId :=
  .read fun h => .write (h.allocate o).2 (.done (h.allocate o).1)

def install (o : Object) (k : Key) : Option Body → Code Memory (Option (Nat × Body) × Object)
  | none => .done (none,o)
  | some f => (alloc ordinary).bind fun i => .done (some (i,f),o.put k (.fresh (.object i)))

theorem installed (h : Memory) (o k b) :
    effect (install o k b) h =
      some (((addMethod h o k b).1,(addMethod h o k b).2.1),(addMethod h o k b).2.2) := by
  cases b <;> rfl

def create (m : Methods) : Code Memory ObjectId :=
  (install ordinary valueOfKey m.value).bind fun a =>
  (install a.2 toStringKey m.string).bind fun b =>
  (alloc b.2).bind fun i =>
  .read fun t => .write {t with extra := ⟨⟨i,a.1,b.1⟩,[]⟩} (.done i)

theorem created (m : Methods) (h : Memory) :
    effect (create m) h = some (make h m) := by
  rw [create,Flow.Linear.sequence,installed]
  dsimp only [Bind.bind,Option.bind]
  rw [Flow.Linear.sequence,installed]
  rfl

theorem focused (m : Methods) (ok : Runs machine (create m) h i t) :
    h.nodes.length ≤ i ∧ t.extra.active.id = i ∧ t.extra.log = [] ∧
    ∃ o, t.node i = some o := by
  rw [Flow.Linear.runs_iff,created,Option.some.injEq] at ok
  obtain ⟨a,b⟩ := Prod.mk.inj ok
  subst i t
  clear ok
  obtain ⟨v,s⟩ := m
  cases v <;> cases s <;>
    refine ⟨?_,rfl,rfl,_,Heap.node_allocate _ _⟩ <;>
    simp only [Heap.allocate,List.length_append,List.length_singleton] <;>
    first | exact Nat.le_refl _ | exact Nat.le_succ _ | exact Nat.le_succ_of_le (Nat.le_succ _)

def leading : Site → Code Memory Unit
  | .length _ (some d) => assign src (indexKey 0) (.primitive d)
  | _ => .done ()

theorem leading_iff : Runs machine (leading site) h () t ↔ First h site t := by
  have done : Runs machine (.done ()) h () t ↔ t = h :=
    ⟨fun step => (Flow.Runs.done_iff.mp step).2.symm,fun eq => eq ▸ .done⟩
  cases site with
  | length _ first => cases first <;> first | exact done | exact assigned
  | _ => exact done

theorem first_iff : ArrayCoercion.first h site = some t ↔ First h site t := by
  refine ⟨ArrayCoercion.prepared,?_⟩
  intro first
  cases site with
  | length _ d =>
    cases d with
    | some => exact assignment.mpr (assigned.mpr first)
    | none => exact congrArg some (Eq.symm first)
  | _ => exact congrArg some (Eq.symm first)

def target (i : Nat) : Site → Code Memory (Nat × Goal)
  | .length m _ => (assign src lengthKey (.object i)).bind fun _ => .done (src,m.goal)
  | .separator false => .done (src,.join (.object i))
  | .separator true =>
    fetch (Arrays.literal (some arrayProto) []) fun o =>
      (alloc o).bind fun j => .done (j,.join (.object i))
  | .item text =>
    fetch (Arrays.construct (some arrayProto) [.object i]) fun o =>
      (alloc o).bind fun j => .done (j,if text then .text else .join .undef)

theorem target_iff {j : Nat} :
    Runs machine (target i site) h (j,g) t ↔ Built h i site ⟨t,j,g⟩ := by
  constructor
  · intro run
    cases site with
    | length =>
      obtain ⟨⟨⟩,_,put,endpt⟩ := Flow.Runs.bind_iff.mp run
      cases endpt
      exact .length (assigned.mp put)
    | separator empty =>
      cases empty with
      | false => cases run;exact .existing
      | true =>
        rw [target,Flow.Linear.runs_iff,Flow.Linear.lookup] at run
        obtain ⟨o,lit,e⟩ := Assign.bind_some_iff.mp run
        cases e
        exact .empty lit rfl
    | item =>
      rw [target,Flow.Linear.runs_iff,Flow.Linear.lookup] at run
      obtain ⟨o,lit,e⟩ := Assign.bind_some_iff.mp run
      cases e
      exact .single (Arrays.construct_iff.mp lit) rfl
  · intro ready
    cases ready with
    | length set => exact Flow.Runs.bind_iff.mpr ⟨(),_,assigned.mpr set,.done⟩
    | existing => exact .done
    | empty lit id =>
      rw [target,lit,Flow.Linear.runs_iff,fetch,Flow.Linear.sequence]
      rw [show effect (alloc _) h = some (j,t) from congrArg some id]
      rfl
    | single built id =>
      rw [target,Arrays.construct_iff.mpr built,Flow.Linear.runs_iff,fetch,Flow.Linear.sequence]
      rw [show effect (alloc _) h = some (j,t) from congrArg some id]
      rfl

def setup (x : Trial) :=
  (leading x.site).bind fun _ => (create x.object).bind fun id => target id x.site

theorem ready_iff :
    Runs machine (setup x) h (i,g) t ↔ Ready h x ⟨t,i,g⟩ := by
  rw [setup,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,a,start,built⟩
    obtain ⟨_,_,made,last⟩ := Flow.Linear.joined.mp built
    rw [created] at made
    cases made
    exact ⟨a,leading_iff.mp start,target_iff.mp last⟩
  · rintro ⟨a,start,built⟩
    exact ⟨(),a,leading_iff.mpr start,
      Flow.Linear.joined.mpr ⟨_,_,created x.object a,target_iff.mpr built⟩⟩

theorem built_back {r : Launch} (built : Built h i site r) :
    ArrayCoercion.build h i site = some r := by
  cases built with
  | length set =>
    rw [ArrayCoercion.build,assignment.mpr (assigned.mpr set)]
    rfl
  | existing => rfl
  | empty lit pair =>
    rw [ArrayCoercion.build,lit]
    dsimp only [Bind.bind,Option.bind]
    rw [pair]; rfl
  | single built pair =>
    rw [ArrayCoercion.build,ArrayCoercion.arrayObject,Arrays.construct_iff.mpr built]
    dsimp only [Bind.bind,Option.bind]
    rw [pair]; rfl

theorem prepared_iff :
    ArrayCoercion.prepare h x = some ⟨t,i,g⟩ ↔ Runs machine (setup x) h (i,g) t := by
  rw [ready_iff]
  refine ⟨ArrayCoercion.ready,?_⟩
  rintro ⟨a,first,built⟩
  rw [ArrayCoercion.prepare,first_iff.mpr first]
  dsimp only [Bind.bind,Option.bind]
  exact built_back built

end JsProof.JSCert.Registered.ArrayConversionVM
