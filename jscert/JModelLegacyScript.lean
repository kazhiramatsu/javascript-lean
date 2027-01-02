import JModelLegacyCommands

/-!
Prepare all global declarations before executing the statements.
Either pass composes at every statement boundary, retaining the entire
heap and the log of traps, callbacks, returns and caught failures.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.Accessors
open Test262 Test262.LegacyAccessors
open GeneratorMeta (V)
open Flow (Plan Runs System)
open Flow.ObjectEffect (normal normal_iff)
variable {Q R : Type} {sys : System World Q R}
  {h t : World} {r : Response} {v : V} {c : LegacyAccessors.Call}

variable {p : Parts LegacyAccessors.State Q R} {cs : List Command}

theorem linked {impl : Command → Task Q R Unit} {rel : World → Command → World → Prop}
    (ok : ∀ {h c t}, Runs sys (impl c) h () t ↔ rel h c t) :
    Runs sys (Flow.Series.compile impl cs) h () t ↔ Trace rel h cs t := by
  induction cs generalizing h with
  | nil =>
    constructor
    · intro done
      cases done
      exact .done
    · intro done
      cases done
      exact .done
  | cons c cs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,a,b⟩
      exact .next (ok.mp a) (ih.mp b)
    · intro run
      cases run with
      | next a b => exact ⟨_,ok.mpr a,ih.mpr b⟩

def declarations (c : Command) : Task Q R Unit :=
  Flow.ObjectEffect.prepare fun h => prepare h c

theorem prepared :
    Runs sys (Flow.Series.compile declarations cs) h () t ↔ Prepared h cs t :=
  linked Flow.ObjectEffect.prepare_iff

theorem invoked_all (m : Matches sys operations p) :
    Runs sys (Flow.Series.compile (command p) cs) h () t ↔ Ran h cs t :=
  linked (step m)

def execute (p : Parts LegacyAccessors.State Q R) (cs : List Command) : Task Q R Unit :=
  (Flow.Series.compile declarations cs).bind fun _ => Flow.Series.compile (command p) cs

theorem executed (m : Matches sys operations p) :
    Runs sys (execute p cs) h () t ↔ ∃ u, Prepared h cs u ∧ Ran u cs t := by
  rw [execute,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,one,two⟩
    exact ⟨_,prepared.mp one,(invoked_all m).mp two⟩
  · rintro ⟨_,one,two⟩
    exact ⟨(),_,prepared.mpr one,(invoked_all m).mpr two⟩

theorem focus (m : Matches sys operations p) {front back : List Command} {c : Command} :
    Runs sys (Flow.Series.compile (command p) (front ++ c::back)) h () t ↔
      ∃ s u, Ran h front s ∧ Runs sys (command p c) s () u ∧ Ran u back t := by
  rw [Flow.Series.append]
  constructor
  · rintro ⟨_,before,rest⟩
    obtain ⟨_,this,after⟩ := Flow.Series.cons.mp rest
    exact ⟨_,_,(invoked_all m).mp before,this,(invoked_all m).mp after⟩
  · rintro ⟨_,_,before,this,after⟩
    exact ⟨_,(invoked_all m).mpr before,Flow.Series.cons.mpr ⟨_,this,(invoked_all m).mpr after⟩⟩

end JsProof.JSCert.Registered.Accessors
