import JModelModuleSourceGuard

/-!
Issue one host request per phase and path, preserving the caller's
state at each host answer. Only a wholly accepted prefix reaches link.
A host refusal has a reason, whereas a link error is a different result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.SourceLoad
open Test262 Test262.ModuleSourceRefusal
open Flow (Plan System Runs)
abbrev Request := DynamicSource.Phase × String
variable {W A : Type} {state after : W} {host : Host} {link : W → Status × W}
  {q : Request} {keys : List Request} {result : Status} {gate path : String}
  {f : Modules.File} {kind : ModuleSourceRefusal.Kind} {i : Importer}

def machine (host : Host) : System W Request (Option Nat) :=
  Flow.plain fun req => .done (host req.1 req.2)

def program (link : W → Status × W) : List Request → Plan W Request (Option Nat) Status
  | [] => .read fun s => .write (link s).2 (.done (link s).1)
  | q :: more => .request q fun
    | none => program link more
    | some reason => .done (.denied reason)

theorem request_iff {k : Option Nat → Plan W Request (Option Nat) A} {a : A} :
    Runs (machine host) (.request q k) state a after ↔
      Runs (machine host) (k (host q.1 q.2)) state a after := by
  rw [Flow.Runs.request_iff]
  constructor
  · rintro ⟨_,r,u,h,ran⟩
    change Runs _ (.done (host q.1 q.2)) _ _ _ at h
    obtain ⟨eq,same⟩ := Flow.Runs.done_iff.mp h
    subst r
    subst u
    exact ran
  · exact fun h => ⟨trivial,_,_,.done,h⟩

theorem load_iff : Runs (machine host) (program link keys) state result after ↔
    load host link state keys = (result,after) := by
  induction keys with
  | nil =>
    rw [program,Flow.Runs.read_iff,Flow.Runs.write_iff,Flow.Runs.done_iff,load]
    cases link state
    exact ⟨fun ⟨a,b⟩ => Prod.ext a b,fun h => by cases h; exact ⟨rfl,rfl⟩⟩
  | cons q more ih =>
    obtain ⟨phase,name⟩ := q
    rw [program,request_iff,load]
    dsimp only
    cases host phase name with
    | none => exact ih
    | some _ =>
      rw [Flow.Runs.done_iff]
      exact ⟨fun ⟨a,b⟩ => Prod.ext a b,fun h => by cases h; exact ⟨rfl,rfl⟩⟩

def Edge (path : String) (f : Modules.File) (gate : String) (kind : ModuleSourceRefusal.Kind) (i : Importer) :=
  path = f.name ∧ i.side = gate ∧ layout kind i = true

theorem keys_eq (p : Edge path f gate kind i) :
    requests i = [(.evaluation,gate),(kind.phase,denied)] := by
  rw [order (checked p.2.2),p.2.1]

theorem blocked (p : Edge path f gate kind i) (state : W) (link : W → Status × W)
    (first : host .evaluation gate = none) {reason : Nat}
    (second : host kind.phase denied = some reason) :
    Runs (machine host) (program link (requests i)) state (.denied reason) state := by
  rw [keys_eq p,program,request_iff]
  dsimp only
  rw [first]
  change Runs _ (program _ [_]) _ _ _
  rw [program,request_iff]
  dsimp only
  rw [second]
  exact .done

theorem refusal_iff : Edge path f gate kind i ↔ Refused path f gate kind i := by
  constructor
  · intro p
    exact ⟨p.1,checked p.2.2,keys_eq p,fun _ _ fn s one _ two =>
      ⟨load_iff.mp (blocked p s fn one two),rfl⟩⟩
  · intro h
    have ord := (order h.parsed).symm.trans h.order
    have eq := congrArg Prod.snd (List.cons.inj ord).1
    exact ⟨h.request,eq,h.parsed.shape⟩

theorem reaches_link (p : Edge path f gate kind i) (state : W) (link : W → Status × W)
    (first : host .evaluation gate = none) (second : host kind.phase denied = none) :
    Runs (machine host) (program link (requests i)) state (link state).1 (link state).2 := by
  rw [load_iff,keys_eq p,load,first]
  simp only [load,second]

end JsProof.JSCert.Registered.SourceLoad
