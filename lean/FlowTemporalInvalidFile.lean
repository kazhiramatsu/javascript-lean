import FlowTemporalInvalidEach

/-!
Equivalence for Temporal invalid-string scripts. Running the plan is
equivalent to the original Executed relation even outside a live realm.
File acceptance retains the original universal quantification and the
same source lexer, parser and non-vacuity conditions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInvalidComposition
open Objects Objects.Temporal TemporalInvalid
open Values (Text)
open GeneratorMeta (V key num str)
open IntrinsicOwn (Reads HasSlot)
open TemporalWorld
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u : World S}
  {r : TemporalInvalid.Realm} {s : Site} {strict : Bool}
  {p : TemporalInvalid.Program} {v : V} {i j a : ObjectId} {x : Text}

def compile (strict : Bool) (r : TemporalInvalid.Realm) (p : TemporalInvalid.Program) :
    Code S Unit :=
  (prepare r p).bind fun pair =>
    seq (slot pair.2 Assign.lengthKey (num p.rows.length))
      (each strict r p pair.1 pair.2 0 p.rows)

def Executes (strict : Bool) (r : TemporalInvalid.Realm) (p : TemporalInvalid.Program)
    (w t : World S) : Prop :=
  Trace (compile strict r p) w () t

theorem executes_iff : Executes strict r p w t ↔
    ∃ i a start, Initialize r w p i a start ∧
      Reads start.heap a Assign.lengthKey (num p.rows.length) ∧
      ForEach strict r p i a start 0 p.rows t := by
  rw [Executes,trace_iff,compile,Runs.bind_iff]
  constructor
  · rintro ⟨⟨_,_⟩,_,init,tail⟩
    obtain ⟨length,calls⟩ := read_step.mp tail
    exact ⟨_,_,_,prepare_iff.mp init,length,each_iff.mp calls⟩
  · rintro ⟨i,a,_,init,length,calls⟩
    exact ⟨(i,a),_,prepare_iff.mpr init,read_step.mpr ⟨length,each_iff.mpr calls⟩⟩

theorem preserves (run : Executes strict r p w t) : w.extendsHeap t := by
  obtain ⟨_,_,_,init,_,calls⟩ := executes_iff.mp run
  exact World.append (prepare_preserves init) (each_preserves calls)

theorem executed_iff : (∃ t, Executes strict r p w t) ↔ Executed strict p r w := by
  constructor
  · rintro ⟨_,run⟩
    obtain ⟨_,_,_,init,length,calls⟩ := executes_iff.mp run
    exact ⟨_,_,_,_,init,length,calls,preserves run⟩
  · rintro ⟨_,_,_,_,init,length,calls,_⟩
    exact ⟨_,executes_iff.mpr ⟨_,_,_,init,length,calls⟩⟩

theorem unique (one : Executes strict r p w t) (two : Executes strict r p w u) : t = u :=
  (TemporalWorld.unique one two).2

def File (strict : Bool) (p : TemporalInvalid.Program) : Prop :=
  p.site.target.Listed ∧ p.site.goal.isSome = true ∧
    p.rows.isEmpty = false ∧ p.attempts.isEmpty = false ∧
    ∀ (S : Type) (r : TemporalInvalid.Realm) (w : World S), Live r p.site w →
      ∃ t, Executes strict r p w t

theorem file_iff : File strict p ↔ Verified strict p := by
  constructor
  · rintro ⟨listed,goal,rows,calls,execute⟩
    exact ⟨listed,goal,rows,calls,fun S r w live => executed_iff.mp (execute S r w live)⟩
  · rintro ⟨listed,goal,rows,calls,execute⟩
    exact ⟨listed,goal,rows,calls,fun S r w live => executed_iff.mpr (execute S r w live)⟩

theorem check_sound (ok : check p = true) (strict : Bool) : File strict p :=
  file_iff.mpr (verified ok strict)

theorem realized (ok : File strict p) :
    ∃ t, Executes strict Example.realm p (Example.world p.site) t :=
  ok.2.2.2.2 _ _ _ (Example.live _)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ File strict p

theorem pass_iff {effective : String} :
    Pass strict effective ↔ TemporalInvalid.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => file_iff

theorem pass {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,check_sound ok strict⟩

end JsProof.Test262.TemporalInvalidComposition
