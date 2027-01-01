import FlowTemporalTypesPreserve

/-!
A proof for an effective Script includes one full VM execution from
the given symbol supply and the fresh exception constructors. The
checked receiver form, global bindings and clean prototype suffice to
establish the initial context. No later context is assumed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTypesComposition
open Objects Objects.Temporal TemporalWorld TemporalTypes
open TemporalInvalid (Site Realm Ready)
open GeneratorMeta (V key ascii)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u v z : World S}
  {r : TemporalInvalid.Realm} {s : Site} {e : TypeErrorInfo} {strict present : Bool}
  {p : TemporalTypes.Program} {x : V} {i j : ObjectId} {a : Attempt}
  {form : Form} {out : Stage} {args : List V} {xs ys : Bag}

open TemporalInvalidComposition (setup setup_iff setup_preserves)

def compile (strict : Bool) (r : TemporalInvalid.Realm) (e : TypeErrorInfo)
    (p : TemporalTypes.Program) : Code S Unit :=
  (samples p.samples).bind fun vs =>
    (array r vs).bind fun arr =>
      (setup r p.binding).bind fun i =>
        seq (omittedFirst strict r e p i) (loop strict r e p i arr vs.length 0 vs)

def Executes (strict : Bool) (r : TemporalInvalid.Realm) (e : TypeErrorInfo)
    (p : TemporalTypes.Program) (w t : World S) : Prop :=
  Trace (compile strict r e p) w () t

theorem execution_iff (ok : Checked p) (live : Global r e p.site w) (clean : Clean r w) :
    Executes strict r e p w t ↔ Executed strict r e p w t := by
  rw [Executes,trace_iff,compile,Runs.bind_iff]
  constructor
  · rintro ⟨vs,u,values,next⟩
    obtain ⟨arr,v,created,rest⟩ := Runs.bind_iff.mp next
    obtain ⟨i,z,init,body⟩ := Runs.bind_iff.mp rest
    obtain ⟨y,attempts,walk⟩ := seq_iff.mp body
    have eval := samples_iff.mp values
    have literal := array_iff.mp created
    have prepared := setup_iff.mp init
    have initial := omitted_iff.mp attempts
    have iterations := loop_iff.mp walk
    have keep := World.append (symbols eval).2.1 (World.append (array_keeps literal)
      (World.append (setup_preserves prepared)
        (World.append (initial_preserves initial) (loop_preserves iterations))))
    exact ⟨vs,arr,i,u,v,z,y,eval,literal,prepared,context ok live clean eval literal prepared,
      initial,iterations,keep⟩
  · rintro ⟨vs,arr,i,u,v,z,y,values,literal,prepared,_,initial,iterations,_⟩
    exact ⟨_,_,samples_iff.mpr values,Runs.bind_iff.mpr ⟨_,_,array_iff.mpr literal,
      Runs.bind_iff.mpr ⟨_,_,setup_iff.mpr prepared,seq_iff.mpr
        ⟨_,omitted_iff.mpr initial,loop_iff.mpr iterations⟩⟩⟩⟩

theorem unique (left : Executes strict r e p w t) (right : Executes strict r e p w u) :
    t = u := (TemporalWorld.unique left right).2

theorem appended {A : Type} {next : Code S A} {answer : A}
    (first : Executes strict r e p w t) :
    Trace (seq (compile strict r e p) next) w answer u ↔ Trace next t answer u := by
  rw [trace_iff,seq_iff,trace_iff]
  constructor
  · rintro ⟨_,start,tail⟩
    cases unique first (trace_iff.mpr start)
    exact tail
  · exact fun tail => ⟨_,trace_iff.mp first,tail⟩

def File (strict : Bool) (p : TemporalTypes.Program) :=
  Checked p ∧ ∀ (S : Type) (r : TemporalInvalid.Realm) (e : TypeErrorInfo) (w : World S),
    Global r e p.site w → Clean r w → ∃ t, Executes strict r e p w t

theorem file_iff : File strict p ↔ Verified strict p := by
  constructor
  · rintro ⟨ok,all⟩
    exact ⟨ok,fun S r e w live clean =>
      (exists_congr fun _ => execution_iff ok live clean).mp (all S r e w live clean)⟩
  · rintro ⟨ok,all⟩
    exact ⟨ok,fun S r e w live clean =>
      (exists_congr fun _ => execution_iff ok live clean).mpr (all S r e w live clean)⟩

theorem realized (ok : File strict p) :
    ∃ r e, ∃ w t : World Unit, Global r e p.site w ∧ Clean r w ∧
      Executes strict r e p w t ∧ w.extendsHeap t := by
  obtain ⟨r,e,w,t,live,clean,run⟩ := TemporalTypes.realized (file_iff.mp ok)
  refine ⟨_,_,_,_,live,clean,(execution_iff ok.1 live clean).mpr run,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,kept⟩ := run
  exact kept

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ File strict p

theorem pass_iff {effective : String} :
    Pass strict effective ↔ TemporalTypes.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr_right' (and_congr_right' file_iff)

theorem pass {src header body : String} {ts : Tokens} {p : TemporalTypes.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,file_iff.mpr (verified ok strict)⟩

end JsProof.Test262.TemporalTypesComposition
