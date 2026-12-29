import Test262ModuleImportFailureSyntax

/-!
A fulfilled await resumes the same declaration and initializes its cell.
A rejected await resumes abruptly. No subsequent initializer is run.
Both the evaluation capability and the import promise carry the original
object. Handler returns are only certified for successful observations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.ModuleImportFailure
open Values
open ModuleLive (Env)
open ModuleImportReaction (Engine Ready Waits)

def Item.commands (i : Item) : ModuleLive.Code :=
  let initial := ModuleLive.Expr.literal .undef
  let d := if i.name = ModuleTree.internal then ModuleLive.Declaration.defaultExpr initial
    else .lexical true initial
  let key := if i.name = ModuleTree.internal then "default" else i.name
  [.declaration i.name d,.publish i.name key]

def moduleSource (owner : String) (items : List Item) : ModuleLive.UnitSource :=
  ⟨owner,items.flatMap Item.commands⟩

def db (owner : String) (items : List Item) :=
  ModuleLive.database [moduleSource owner items]

def initial (owner : String) (items : List Item) :=
  ModuleLive.instantiate (db owner items) [moduleSource owner items]

def waits (o : Async.Outcome) : Prop :=
  ∃ q, ModuleImportReaction.start true .resume o = some q ∧ Ready .resume o q

def delivered (o : Async.Outcome) : Prop :=
  ∃ q, ModuleImportReaction.start false .check o = some q ∧ Ready .check o q

def Pending (owner : String) (s : Env) (items : List Item) :=
  ∀ i ∈ items, ModuleLive.get s ⟨owner,i.name⟩ = some (.raised .reference)

def tdz (owner : String) (s : Env) (items : List Item) :=
  items.all (fun i => decide (ModuleLive.get s ⟨owner,i.name⟩ = some (.raised .reference)))

theorem pending {owner s items} (ok : tdz owner s items = true) : Pending owner s items :=
  fun i h => of_decide_eq_true (ModuleTree.all_checked ok i h)

def checkRun (owner : String) (message : Text) : Env → List Item → Bool
  | _,[] => false
  | s,⟨x,.literal d⟩::rest =>
    match ModuleLive.initializeValue s ⟨owner,x⟩ (.scalar d) with
    | none => false
    | some t => checkRun owner message t rest
  | s,⟨x,.reject true m⟩::rest =>
    decide (m = message) && tdz owner s (⟨x,.reject true m⟩::rest)
  | _,⟨_,.reject false _⟩::_ => false

inductive Aborts (owner : String) (message : Text) : Env → List Item → Env → Prop where
  | earlier : waits (.fulfilled (.scalar d)) →
      ModuleLive.initializeValue s ⟨owner,x⟩ (.scalar d) = some t →
      Aborts owner message t rest u → Aborts owner message s (⟨x,.literal d⟩::rest) u
  | first : ObservedError message → waits failed → delivered failed →
      Pending owner s (⟨x,.reject true message⟩::rest) →
      Aborts owner message s (⟨x,.reject true message⟩::rest) s

theorem aborted {owner message s items} (h : checkRun owner message s items = true) :
    ∃ t, Aborts owner message s items t := by
  induction items generalizing s with
  | nil => cases h
  | cons i rest ih =>
    obtain ⟨x,input⟩ := i
    cases input with
    | literal d =>
      rw [checkRun] at h
      cases step : ModuleLive.initializeValue s ⟨owner,x⟩ (.scalar d) with
      | none => rw [step] at h; contradiction
      | some t =>
        rw [step] at h
        obtain ⟨u,proof⟩ := ih h
        exact ⟨u,.earlier (ModuleImportReaction.ordered true .resume rfl) step proof⟩
    | reject kind text =>
      cases kind with
      | false => cases h
      | true =>
        rw [checkRun,Bool.and_eq_true,decide_eq_true_eq] at h
        cases h.1
        exact ⟨s,.first (observed_error _) (ModuleImportReaction.ordered true .resume rfl)
          (ModuleImportReaction.ordered false .check rfl) (pending h.2)⟩

theorem Aborts.unique {owner m n s items u t} (a : Aborts owner m s items t)
    (b : Aborts owner n s items u) : m = n ∧ t = u := by
  induction a with
  | earlier _ init _ ih =>
    cases b with
    | earlier _ step more =>
      cases Option.some.inj (init.symm.trans step)
      exact ih more
  | first => cases b; exact ⟨rfl,rfl⟩

theorem Aborts.suffix {owner msg s items t} (h : Aborts owner msg s items t) :
    ∃ pre x rest, items = pre ++ ⟨x,.reject true msg⟩::rest ∧
      (∀ i ∈ pre, ∃ d, i.input = .literal d) ∧ Pending owner t (⟨x,.reject true msg⟩::rest) := by
  induction h with
  | first _ _ _ waiting =>
    exact ⟨[],_,_,rfl,(fun _ h => by cases h),waiting⟩
  | @earlier d s x t rest u _ _ _ ih =>
    obtain ⟨pre,y,after,rfl,earlier,waiting⟩ := ih
    refine ⟨⟨x,.literal d⟩ :: pre,y,after,rfl,?_,waiting⟩
    intro i inside
    cases inside with
    | head => exact ⟨d,rfl⟩
    | tail _ h => exact earlier i h

end JsProof.Test262.ModuleImportFailure
