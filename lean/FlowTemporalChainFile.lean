import FlowTemporalChainHidden

/-!
Full Script equivalence for Object.entries over one or two year
bags. The input domain consists of live Temporal realms with a fresh
Script environment. The canonical execution computes every allocation
and the final global environment from that input. The legacy relation
leaves hidden slots and the symbol supply of the enumerated world open.
Its observable result is unique as stated in determined. See variation
for executions disagreeing on a hidden field.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalChainComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key str)
open TemporalMerge (Params Calendars At OptionAt put)
open TopLevel (Env)
open TemporalDense
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j id opt : ObjectId} {v z : DateValue} {r : TemporalMerge.Realm}
  {strict reject : Bool} {p : Params} {e f g : Env}
  {target : Object} {fields : Fields} {args : List V} {exp : TemporalMerge.Expected}
open TemporalWith (Plan)
open TemporalChain (Assertion)
variable {ctx : TemporalChain.Program} {x : Assertion} {xs ys : List Assertion}
  {name : String} {ref src h : ObjectId} {extra : Option ObjectId} {other : Option Fields}
  {original : DateValue}

open TemporalMerge (Live)
open TemporalMerge.Example (world realm)

structure File (strict : Bool) (ctx : TemporalChain.Program) : Prop where
  factory : ctx.params.factory.Listed
  method : ctx.params.site.target.Listed
  possible : Live realm ctx.params (world ctx.params)
  execution : ∀ (S : Type) (r : TemporalMerge.Realm) (w : World S) (a : Calendars),
    Live r ctx.params w → ∃ g t b, TemporalDense.Pass (run strict r ctx g) w a t b

theorem file_iff :
    File strict ctx ↔ TemporalChain.Verified strict ctx := by
  constructor
  · intro h
    refine ⟨h.factory,h.method,h.possible,?_⟩
    intro S r w a live
    obtain ⟨g,t,b,ran⟩ := h.execution S r w a live
    obtain ⟨i,id,h,u,e,f,m,l,executed⟩ := execution_iff.mp ran
    exact ⟨i,id,h,u,e,f,m,l,g,t,b,executed⟩
  · intro h
    refine ⟨h.factory,h.method,h.possible,?_⟩
    intro S r w a live
    obtain ⟨i,id,h,u,e,f,m,l,g,t,b,executed⟩ := h.execution S r w a live
    exact ⟨g,t,b,execution_iff.mpr ⟨i,id,h,u,e,f,m,l,executed⟩⟩

theorem constructed (strict : Bool) (ok : TemporalChain.ready ctx) : File strict ctx := by
  refine ⟨TemporalBuiltin.listed (TemporalMerge.known ctx.params.kind).1,
    TemporalBuiltin.listed (TemporalMerge.known ctx.params.kind).2,TemporalMerge.Example.live _,?_⟩
  intro S r w a live
  obtain ⟨g,t,b,_,_,ran,_⟩ := canonical_result strict ok live a
  exact ⟨g,t,b,ran⟩

theorem concrete_variation (strict : Bool) (ok : TemporalChain.ready ctx) :
    ∃ g t b u, TemporalDense.Pass (run strict realm ctx g true) (world ctx.params) (fun _ => none) t b ∧
      TemporalDense.Pass (run strict realm ctx g) (world ctx.params) (fun _ => none) u b ∧
      t.heap = u.heap ∧ u ≠ t := by
  have live := TemporalMerge.Example.live ctx.params
  obtain ⟨g,t,b,_,first,second,_⟩ := canonical_result strict ok live (fun _ => none)
  obtain ⟨u,other,same,diff⟩ := variation ok live second
  exact ⟨g,t,b,u,first,other,same,diff⟩

def Pass (mode : Bool) (effective : String) :=
  ∃ ts p, LexedWith TemporalChain.lexAll mode effective ts ∧
    TemporalChain.parse ts = some p ∧ File mode p

theorem pass_iff {effective : String} :
    Pass strict effective ↔ TemporalChain.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => file_iff

theorem pass {src header body : String} {ts : TemporalChain.Tokens} {p : TemporalChain.Program}
    (raw : src = header ++ body) (comment : headerOK header = true)
    (tokens : TemporalChain.lexAll body = .ok ts) (parsed : TemporalChain.parse ts = some p)
    (ok : TemporalChain.ready p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ raw comment tokens strict,parsed,constructed strict ok⟩

end JsProof.Test262.TemporalChainComposition
