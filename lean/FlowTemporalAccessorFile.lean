import FlowTemporalAccessorSeries

/-!
Script-level equivalence keeps the original checked syntax and all
compatible worlds. The extended postcondition exposes the exact final
environment, global object, heap extent and symbol supply.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalAccessorComposition
open Objects Objects.Temporal TemporalAccessor
open GeneratorMeta (V key)
open TopLevel (Env)
open TopLevel.Constants (Declared Pending Initialized)
open Projection (Scalar)
variable {S : Type} {w t u z : World S} {r : TemporalAccessor.Realm}
  {a : Row} {s : Site} {strict : Bool} {p : TemporalAccessor.Program}
  {sys : TemporalWorld.Machine S} {i : ObjectId} {v : Payload}
  {xs ys : List Row} {e f g : Env} {x : String} {k : Key} {global : Object}

open Flow.Counter

def compile (strict : Bool) (r : TemporalAccessor.Realm) (p : TemporalAccessor.Program) :
    Code (State S) Unit :=
  seq (left (declareAll strict (names p.rows))) (rows strict r p.site p.rows)

def Executes (strict : Bool) (p : TemporalAccessor.Program) (r : TemporalAccessor.Realm)
    (global : Object) (w t : World S) : Prop :=
  ∃ f, Trace (compile strict r p) (⟨global,[]⟩,w) () (f,t)

theorem post (ok : Checked p) (live : Live r p.site w)
    (run : Trace (compile strict r p) (⟨global,[]⟩,w) () (f,t)) :
    f.target = global ∧ w.extendsHeap t ∧
      t.heap.nodes.length = w.heap.nodes.length + p.rows.length ∧ t.symbol = w.symbol := by
  obtain ⟨_,decl,body⟩ := left_step.mp run
  obtain ⟨kept,target,sz,symbol⟩ := extent ((series_iff live).mp body)
  exact ⟨target.trans (reserved ok.distinct decl).1,kept,sz,symbol⟩

theorem execution_iff (ok : Checked p) (live : Live r p.site w) :
    Executes strict p r global w t ↔ Executed strict p r global w t := by
  constructor
  · rintro ⟨f,run⟩
    obtain ⟨_,decl,body⟩ := left_step.mp run
    have h := post ok live run
    exact ⟨_,f,declared_iff.mp decl,(reserved ok.distinct decl).2,
      (series_iff live).mp body,h.2.1,h.1⟩
  · rintro ⟨_,f,decl,_,body,_⟩
    exact ⟨f,left_step.mpr ⟨_,declared_iff.mpr decl,(series_iff live).mpr body⟩⟩

theorem unique (one : Executes strict p r global w t)
    (two : Executes strict p r global w u) : t = u := by
  obtain ⟨_,a⟩ := one
  obtain ⟨_,b⟩ := two
  exact congrArg Prod.snd (determined a b)

theorem appended {next : Code (State S) Unit}
    (run : Trace (compile strict r p) (⟨global,[]⟩,w) () (f,t)) :
    Trace (seq (compile strict r p) next) (⟨global,[]⟩,w) () (g,u) ↔
      Trace next (f,t) () (g,u) := by
  rw [seq_iff]
  constructor
  · rintro ⟨_,first,tail⟩
    cases determined run first
    exact tail
  · exact fun h => ⟨_,run,h⟩

def File (strict : Bool) (p : TemporalAccessor.Program) : Prop :=
  Checked p ∧ ∀ (S : Type) (r : TemporalAccessor.Realm) (global : Object) (w : World S),
    Live r p.site w → ∃ t, Executes strict p r global w t

theorem file_iff : File strict p ↔ Verified strict p := by
  constructor
  · rintro ⟨ok,all⟩
    exact ⟨ok,fun S r global w live =>
      (exists_congr fun _ => execution_iff ok live).mp (all S r global w live)⟩
  · rintro ⟨ok,all⟩
    exact ⟨ok,fun S r global w live =>
      (exists_congr fun _ => execution_iff ok live).mpr (all S r global w live)⟩

theorem realized (ok : File strict p) :
    ∃ r, ∃ w t : World Unit, Live r p.site w ∧ Executes strict p r {} w t := by
  obtain ⟨t,run⟩ := ok.2 _ _ {} _ (Example.live p.site)
  exact ⟨_,_,t,Example.live p.site,run⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ File strict p

theorem pass_iff {effective : String} :
    Pass strict effective ↔ TemporalAccessor.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr_right' (and_congr_right' file_iff)

theorem pass {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,file_iff.mpr (verified ok strict)⟩

end JsProof.Test262.TemporalAccessorComposition
