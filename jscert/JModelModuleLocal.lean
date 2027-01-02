import JModelModuleLocalStep
import JModelPipeline

/-!
Module declarations are reserved before body execution. The common
statement plan can split at any command boundary of the initialized
body, retaining the same binding store. The global target is unchanged.
The module goal consumes the original spelling without a script prefix.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ModuleLocals
open Test262 Test262.ModuleLocal
open Flow (Plan System)
variable {Q R : Type} {sys : System Store Q R} {s t : Store}
  {xs ys : ModuleLocal.Program}

def prepare (c : ModuleLocal.Stmt) : Plan Store Q R Unit :=
  change fun s => reserve s c

def create (xs : ModuleLocal.Program) : Plan Store Q R Unit := Flow.Series.compile prepare xs
def body (xs : ModuleLocal.Program) : Plan Store Q R Unit := Flow.Series.compile command xs

theorem create_iff : Flow.Runs sys (create xs) s () t ↔ Instantiated s xs t := by
  unfold create
  induction xs generalizing s with
  | nil =>
    rw [Flow.Series.empty]
    constructor
    · rintro rfl; exact .nil
    · intro h; cases h; rfl
  | cons x xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨u,step,more⟩
      exact .cons (change_iff.mp step) (ih.mp more)
    · intro h
      cases h with
      | cons step more => exact ⟨_,change_iff.mpr step,ih.mpr more⟩

theorem body_iff : Flow.Runs sys (body xs) s () t ↔ ModuleLocal.Runs s xs t := by
  unfold body
  induction xs generalizing s with
  | nil =>
    rw [Flow.Series.empty]
    constructor
    · rintro rfl; exact .nil
    · intro h; cases h; rfl
  | cons x xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨u,step,more⟩
      exact .cons (command_iff.mp step) (ih.mp more)
    · intro h
      cases h with
      | cons step more => exact ⟨_,command_iff.mpr step,ih.mpr more⟩

theorem split_body :
    Flow.Runs sys (body (xs ++ ys)) s () t ↔
      ∃ u, Flow.Runs sys (body xs) s () u ∧ Flow.Runs sys (body ys) u () t := Flow.Series.append

def evaluate (p : ModuleLocal.Program) : Plan Store Q R Unit :=
  (create p).bind fun _ => body p

theorem evaluation_iff :
    Flow.Runs sys (evaluate xs) s () t ↔
      ∃ u, Instantiated s xs u ∧ ModuleLocal.Runs u xs t := by
  rw [evaluate,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,u,init,run⟩
    exact ⟨u,create_iff.mp init,body_iff.mp run⟩
  · rintro ⟨u,init,run⟩
    exact ⟨(),u,create_iff.mpr init,body_iff.mpr run⟩

theorem target (run : Flow.Runs sys (evaluate xs) s () t) : t.target = s.target := by
  obtain ⟨_,first,last⟩ := evaluation_iff.mp run
  exact last.unchanged.trans first.unchanged

def Loaded (sys : System Store Q R) (source : String) : Prop :=
  ∃ header text, source = header ++ text ∧ headerGrammar header = true ∧
    Flow.wp sys (decode ModuleLocal.lexAll ModuleLocal.parse text)
      (fun p u => u = initial ∧ Modules.admissible (record p) = true ∧
        ∃ t, Flow.Runs sys (evaluate p) u () t) initial

theorem file (sys : System Store Q R) {source : String} :
    ModuleLocal.Pass source ↔ Loaded sys source := by
  constructor
  · rintro ⟨header,text,ts,p,u,t,original,comments,scan,parsed,h,_⟩
    exact ⟨header,text,original,(headerOK_eq header).symm.trans comments,
      p,initial,decode_iff.mpr ⟨ts,scan,parsed,rfl⟩,rfl,h.valid,t,
      evaluation_iff.mpr ⟨u,h.prepared,h.evaluated⟩⟩
  · rintro ⟨header,text,original,comments,p,s,read,eq,valid,t,run⟩
    subst s
    obtain ⟨ts,scan,parsed,_⟩ := decode_iff.mp read
    obtain ⟨u,init,steps⟩ := evaluation_iff.mp run
    exact ⟨header,text,ts,p,u,t,original,(headerOK_eq header).trans comments,scan,parsed,
      ⟨valid,init,steps⟩,target run⟩

end JsProof.JSCert.Registered.ModuleLocals
