import FlowConstructorCheckPlan

/-!
The initializer describes the actual origin of a lookup. Its preparation
events use the caller's time value and remain visible at the boundary
before method lookup. These preparations never consume argument IDs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ConstructorCheck
open Constructors
open Properties (Table Method)
open Values (Text Number)
open Flow (Runs)

variable {A B : Type} {sys : Flow.System Nat Empty Unit}
  {n m k : Nat} {now : Number} {p : Path} {a : Attempt} {form : Probe}
  {table : Table} {entry : Method} {names : List String}

def events (now : Number) : Initializer → List Preparation
  | .dateNow => [.time now,.instance "Date"]
  | .view16 => [.buffer false 16,.instance "DataView"]
  | .map => [.instance "Map"]
  | .set => [.instance "Set"]
  | .weakMap => [.instance "WeakMap"]
  | .weakSet => [.instance "WeakSet"]
  | .pendingPromise => [.instance "Promise",.executor]
  | .regexpEmpty => [.instance "RegExp"]
  | .symbol => [.freshSymbol]
  | .oneBigInt => [.primitiveBigInt]
  | .weakReference => [.instance "WeakRef"]
  | .registry => [.instance "FinalizationRegistry"]
  | .buffer0 => [.buffer false 0]
  | .buffer8 => [.buffer false 8]
  | .shared1 => [.buffer true 1]
  | .shared8 => [.buffer true 8]
  | .alias path => [.alias path]

def prepare (now : Number) (init : Initializer) : Code (Origin × List Preparation) :=
  .done (init.origin,events now init)

theorem prepared (init : Initializer) (now : Number) :
    Initialized now init init.origin (events now init) := by
  cases init <;> constructor

theorem prepare_iff {init : Initializer} {origin : Origin} {log : List Preparation} :
    Runs sys (prepare now init) n (origin,log) m ↔
      Initialized now init origin log ∧ n = m := by
  constructor
  · intro ran
    cases ran
    exact ⟨prepared _ _,rfl⟩
  · rintro ⟨ok,rfl⟩
    cases ok <;> exact .done

def follow (name : String) (origin : Origin) (p : Path) : Option (List String) :=
  if p.root = name then
    match origin,p.rest with
    | .prototype owner,[key] => some [owner,"prototype",key]
    | .alias source,[] => some source.names
    | _,_ => none
  else none

def identify (now : Number) (setup : Option Binding) (p : Path) : Code (List String) :=
  match setup with
  | none => .done p.names
  | some b =>
    (prepare now b.init).bind fun out =>
      require (follow b.name out.1 p) "invalid receiver or method alias"

theorem identify_iff {setup : Option Binding} :
    Runs sys (identify now setup p) n names m ↔ Resolves now setup p names ∧ n = m := by
  rw [← resolve_iff now]
  cases setup with
  | none =>
    rw [identify,Runs.done_iff,resolve]
    exact and_congr ⟨congrArg some,Option.some.inj⟩ Iff.rfl
  | some b =>
    rw [identify,Runs.bind_iff]
    constructor
    · rintro ⟨⟨_,_⟩,_,created,tail⟩
      obtain ⟨ok,rfl⟩ := prepare_iff.mp created
      obtain ⟨hit,eq⟩ := require_iff.mp tail
      change follow b.name b.init.origin p = some names ∧ _
      rw [ok.origin]
      exact ⟨hit,eq⟩
    · rintro ⟨hit,eq⟩
      exact ⟨_,_,prepare_iff.mpr ⟨prepared _ _,rfl⟩,require_iff.mpr ⟨hit,eq⟩⟩

def select (table : Table) (names : List String) : Code Method :=
  require (Constructors.lookup table names) "method is missing or ambiguous"

theorem select_iff : Runs sys (select table names) n entry m ↔
    Binds table names entry ∧ n = m := by
  rw [select,require_iff,lookup_iff]

theorem bound_step {next : Method → Code A} {result : A} :
    Runs sys ((select table names).bind next) n result m ↔
    ∃ method, Binds table names method ∧ Runs sys (next method) n result m := by
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨_,_,got,tail⟩
    obtain ⟨hit,rfl⟩ := select_iff.mp got
    exact ⟨_,hit,tail⟩
  · rintro ⟨_,hit,tail⟩
    exact ⟨_,_,select_iff.mpr ⟨hit,rfl⟩,tail⟩

def target (table : Table) (now : Number) (a : Attempt) : Code Method :=
  (identify now a.setup a.target).bind (select table)

theorem target_iff : Runs sys (target table now a) n entry m ↔
    (∃ names, Resolves now a.setup a.target names ∧ Binds table names entry) ∧ n = m := by
  rw [target,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,got,chosen⟩
    obtain ⟨path,rfl⟩ := identify_iff.mp got
    obtain ⟨hit,eq⟩ := select_iff.mp chosen
    exact ⟨⟨_,path,hit⟩,eq⟩
  · rintro ⟨⟨_,path,hit⟩,eq⟩
    exact ⟨_,_,identify_iff.mpr ⟨path,rfl⟩,select_iff.mpr ⟨hit,eq⟩⟩

end JsProof.Test262.ConstructorCheck
