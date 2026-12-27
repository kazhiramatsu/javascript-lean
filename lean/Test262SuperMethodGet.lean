import Test262SuperMethodScope

/-!
A successful lookup starts at the current prototype of the home
object. Both [[Get]] and the optional Call use the method's actual this.
The getter or function may mutate the heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SuperMethod
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open Objects.Compound.Property (Expression Hooks)
open JsProof.Test262.Runtime (Lexeme)

abbrev Invoke := World → V → V → Option (Outcome State V)

def Gets (ops : Hooks State) (s : Scope) (n : Name) (h : World) (v : V) (t : World) :=
  ∃ home parent, h.node s.home = some home ∧ home.prototype = some parent ∧
    Get ops.calls h parent (.string n.text) (.object s.self) h.nodes.length (.normal v,t)

def Calls (ops : Hooks State) (s : Scope) (n : Name) (invoke : Invoke)
    (h : World) (v : V) (t : World) :=
  ∃ fn u, Gets ops s n h fn u ∧ invoke u fn (.object s.self) = some (.normal v,t)

variable {ops : Hooks State} {s : Scope} {n : Name} {invoke : Invoke}
  {h u t : World} {v : V}

theorem call_iff :
    SuperRef.call ops s.home s.receiver n.index invoke h = some (.normal v,t) ↔
      Calls ops s n invoke h v t := by
  unfold SuperRef.call Objects.Compound.chain
  constructor
  · intro ok
    obtain ⟨⟨status,z⟩,ready,ok⟩ := unpack ok
    cases status <;> try cases ok
    rename_i ref
    obtain ⟨b,k,self⟩ := ref
    obtain ⟨⟨result,w⟩,read,ok⟩ := unpack ok
    cases result <;> try cases ok
    rename_i pair
    obtain ⟨loc,fn⟩ := pair
    obtain ⟨mid,o,receiver,name,node,base⟩ := SuperRef.resolved.mp ready
    change some (.normal (.object s.self),h) = some ((.normal self : Objects.Completion V),mid) at receiver
    cases receiver
    change some (.normal (.primitive (.text n.text)),h) =
      some ((.normal k : Objects.Completion V),z) at name
    cases name
    obtain ⟨obj,_,prop,_,coerce,key,get,rfl⟩ := SuperRef.normal_read.mp read
    change b = _ at base
    cases base
    cases parent : o.prototype with
    | none =>
      dsimp only at coerce
      rw [parent] at coerce
      cases coerce
    | some p =>
      dsimp only at coerce
      rw [parent] at coerce
      cases coerce
      cases key
      exact ⟨fn,_,⟨o,_,node,parent,get⟩,ok⟩
  · rintro ⟨fn,w,⟨o,p,node,parent,get⟩,called⟩
    let ref : SuperRef.Pending := ⟨.object p,.primitive (.text n.text),.object s.self⟩
    let loc : SuperRef.Location := ⟨.object p,.string n.text,.object s.self⟩
    have ready : SuperRef.resolve s.home s.receiver n.index h = some (.normal ref,h) :=
      SuperRef.resolved.mpr ⟨h,o,rfl,rfl,node,by rw [parent]; rfl⟩
    have read : SuperRef.read ops h ref = some (.normal (loc,fn),w) :=
      SuperRef.normal_read.mpr ⟨p,h,.string n.text,h,rfl,rfl,get,rfl⟩
    exact repack ready (repack read called)

def plainRead : Invoke := fun h v _ => some (.normal v,h)

theorem get_iff :
    SuperRef.evaluate ops s.home s.receiver n.index h = some (.normal v,t) ↔
    Gets ops s n h v t := by
  change SuperRef.call ops s.home s.receiver n.index plainRead h = some (.normal v,t) ↔ _
  rw [call_iff]
  constructor
  · rintro ⟨_,_,get,done⟩
    cases done
    exact get
  · intro get
    exact ⟨_,_,get,rfl⟩

def Query.Read (q : Query) (s : Scope) (h : World) (v : V) (t : World) :=
  q.valid = true ∧ FoundMethod s (q.form.frames s) ∧ Gets plain s q.name h v t

theorem query_iff {q : Query} :
    q.run s h = some (.normal v,t) ↔ q.Read s h v t := by
  constructor
  · intro ok
    have valid : q.valid = true := by
      cases valid : q.valid with
      | true => rfl
      | false => rw [Query.run,valid] at ok;cases ok
    rw [direct_equivalence valid] at ok
    exact ⟨valid,inherited _ _,get_iff.mp ok⟩
  · rintro ⟨valid,_,get⟩
    rw [direct_equivalence valid]
    exact get_iff.mpr get
end JsProof.Test262.SuperMethod
