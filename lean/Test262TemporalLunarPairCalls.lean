import Test262TemporalLunarPairFactory

/-!
The error object must be allocated after the two successful
constructions. The final call takes the original, unconstrained field
bag and adjusts its month during calendar resolution.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLunarPair
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Civil
open TemporalMerge (Params)
open TemporalLunarDelta (payload allowed bag dateFields numeric present allRead readAll)
open TemporalLunarUpdate (midnight)
open TemporalDistance (Host Live)
open GeneratorMeta (ascii)
open Objects.Intl
open TemporalMerge (Calendars put)
open TemporalLunarDelta (Built build)
open TemporalLunarUpdate (Held assigned Projection project)
open TemporalLunarReverse (Argument literal)

variable {S : Type} {w t : World S} {r : Host} {p : Params}
  {x : Row} {o : Overflow} {a b : DateValue} {i j : ObjectId}

def rejection : Enumerate.Fields :=
  [(ascii "overflow",.primitive (.text (ascii "reject")))]

def Throws (strict : Bool) (r : Host) (p : Params) (x : Row) (n : Nat) (w t : World S) :=
  let fs := outside p.kind x n
  TemporalBuiltin.Resolved strict w.heap r.root r.factory p.factory ∧
    ∃ u v, Argument r w (arguments p fs) u ∧ Argument r u rejection v ∧
      Fault.Fails p.system p.kind (fs.prepare p.system.eras p.kind) true .invalid ∧
      TemporalInvalid.Caught r.base v t

theorem reject (strict : Bool) (live : Live r p w) (ok : Cases p o x a b) :
    ∃ t, Throws strict r p x o.reject w t ∧ w.extendsHeap t := by
  obtain ⟨u,arg,e⟩ := literal r w ok.strict
  obtain ⟨v,opts,f⟩ := literal r u (fs:=rejection) (by decide)
  have ex := World.append e f
  obtain ⟨t,fail,g⟩ := TemporalInvalid.caught (live.keep ex).before.fields.live.global.site
  exact ⟨t,⟨live.before.fields.live.lookup strict,u,v,arg,opts,ok.bound.negative,fail⟩,
    World.append ex g⟩

def Constrains (strict : Bool) (r : Host) (p : Params) (o : Overflow) (x : Row)
    (b : DateValue) (w t : World S) :=
  TemporalBuiltin.Resolved strict w.heap r.root r.factory p.factory ∧
    ∃ u j, Argument r w (arguments p (outside p.kind x o.constrain)) u ∧
      Limit p x o b ∧ Built r u p.kind b j t ∧ t.internal j = some (payload p.kind b)

theorem constrain (strict : Bool) (live : Live r p w) (ok : Cases p o x a b) :
    ∃ t, Constrains strict r p o x b w t ∧ w.extendsHeap t := by
  obtain ⟨u,arg,e⟩ := literal r w ok.defaultArgs
  obtain ⟨j,t,made,f⟩ := build r u ok.bound.valid
  exact ⟨t,⟨live.before.fields.live.lookup strict,u,j,arg,ok.bound,made,made.1.2.2.2.1⟩,
    World.append e f⟩

def Body (strict : Bool) (r : Host) (l : Layout) (x : Row) (i : ObjectId) (w t : World S) :=
  allRead w.heap i x.fields ∧
    ∃ a b u v, Pair strict r l.params x a w u ∧
      Throws strict r l.params x l.excess.reject u v ∧
      Constrains strict r l.params l.excess x b v t

theorem runBody {l : Layout} (strict : Bool) (live : Live r l.params w)
    (node : w.heap.node i = some (bag r x.fields)) (ok : checkRow l x) :
    ∃ t, Body strict r l x i w t ∧ w.extendsHeap t := by
  obtain ⟨a,b,h⟩ := casesOf ok
  obtain ⟨u,twice,e⟩ := issue strict live h
  obtain ⟨v,fail,f⟩ := reject strict (live.keep e) h
  have prior := World.append e f
  obtain ⟨t,last,g⟩ := constrain strict (live.keep prior) h
  exact ⟨t,⟨readAll node h.literal,a,b,u,v,twice,fail,last⟩,World.append prior g⟩

end JsProof.Test262.TemporalLunarPair
