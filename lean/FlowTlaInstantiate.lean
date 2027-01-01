import FlowTlaRun

/-! The empty world receives a live module capability, then the
initial variable cells, then one cell per lexical declaration. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TlaComposition
open ModuleAwait (Clock World Program Decl Expr Operand Iteration LoopHead V Outcome normal)
open Flow.Linear (Code effect store expansion machine fetch insist lookup sequence test
  store_read store_write store_test store_bind store_then store_fetch)

def seed (x : String) : ModuleAwait.Decl → Task Unit
  | .factory => .read fun w =>
    let (v,t) := w.ref .factory
    .write {t with env := ⟨x,.factory,some v⟩ :: t.env} (.done ())
  | kind => Flow.Linear.modify fun w => {w with env := ⟨x,kind,none⟩ :: w.env}

def reserve : List (String × ModuleAwait.Decl) → Task Unit
  | [] => .done ()
  | (x,kind) :: rest => (seed x kind).bind fun _ => reserve rest

theorem reserve_eq (xs : List (String × ModuleAwait.Decl)) (s : World) :
    store (reserve xs) s = some (ModuleAwait.reserve s xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons entry xs ih =>
    obtain ⟨x,k⟩ := entry
    rw [reserve,store_then]
    cases k <;> exact ih _

def empty : World := {clock := {}}

def instantiate (scope : ModuleAwait.Scope) : Task Unit :=
  (clock.lift id beginModule).bind fun _ =>
    .read fun w =>
      let env := scope.variables.map (fun x => ModuleAwait.Cell.mk x .variable (some ModuleAwait.undef))
      .write {clock := w.clock,env} (reserve scope.lexical)

theorem instantiate_eq (scope : ModuleAwait.Scope) :
    store (instantiate scope) empty = ModuleAwait.instantiate scope := by
  rw [instantiate,store_then,Flow.Linear.lift_store]
  change ((store beginModule {}).map _ >>= _) = _
  rw [begin_eq,ModuleAwait.instantiate]
  cases ModuleAwait.beginModule with
  | none => rfl
  | some c => exact reserve_eq _ _

theorem instantiate_iff {scope : ModuleAwait.Scope} {w : World} :
    Flow.Runs machine (instantiate scope) empty () w ↔ ModuleAwait.instantiate scope = some w := by
  rw [Flow.Linear.store_iff,instantiate_eq]

def start (p : ModuleAwait.Program) : Task Unit :=
  insist p.valid (instantiate (p.collect {}))

def program (p : ModuleAwait.Program) : Action :=
  (start p).bind fun _ => (run p).bind fun r => clock.lift id (complete (ModuleAwait.moduleResult r))

theorem execute_eq (p : ModuleAwait.Program) :
    effect (program p) empty = ModuleAwait.execute p := by
  rw [program,Flow.Linear.resume,start,store_test,instantiate_eq,ModuleAwait.execute]
  cases p.valid with
  | false => rfl
  | true =>
    cases ModuleAwait.instantiate (p.collect {}) with
    | none => rfl
    | some w =>
      change effect ((run p).bind _) w = (ModuleAwait.run p w >>= _)
      rw [sequence,run_eq]
      cases ModuleAwait.run p w with
      | none => rfl
      | some q =>
        dsimp only [Option.bind_eq_bind,Option.bind]
        rw [Flow.Linear.lift_eq,complete_eq]
        dsimp only [clock,Flow.Linear.projection,id]
        cases ModuleAwait.complete q.2.clock (ModuleAwait.moduleResult q.1) <;> rfl

end JsProof.Test262.TlaComposition
