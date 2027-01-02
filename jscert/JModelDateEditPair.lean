import JModelDateEditFile

/-!
Two arbitrary accepted date setter bodies use separate local bindings
and one shared date realm. Even if the second body changes its subject
repeatedly, the first subject retains its exact final slot and is
distinct from the second one.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.DateWrite
open Test262 Test262.DateSetter Objects Objects.Dates
open DateRealm (Holds Created)
open DateTable (Table Wrote Read)
open DateStatic (Ready)
open Flow (Runs)
open Flow.Linear (Code machine fetch fetching require require_iff)
variable {S : Type} {r : Table} {fn i j k : ObjectId} {w t u z : World S}
  {e old v out last : Epoch} {m : Method} {ns : List Epoch} {b : Birth}
  {q : DateSetter.Row} {xs ys rows : List DateSetter.Row}

variable {left right src other : String} {mode strict : Bool} {p p' : DateSetter.Program}

def pair (r : Table) (right : String) : DateSetter.Program →
    Code (World S) (Subject × DateSetter.Program × Subject) :=
  ReadProgram.link (compile r) TemporalLex.lexAll DateSetter.parse (fun _ => compile r) right

def Both (r : Table) (fn : ObjectId) (p p' : DateSetter.Program) (w : World S)
    (y : Subject × DateSetter.Program × Subject) (t : World S) :=
  y.2.1 = p' ∧ Ready r fn t ∧ Holds r.realm t y.1.1 y.1.2 ∧
    Holds r.realm t y.2.2.1 y.2.2.2 ∧ y.1.1 ≠ y.2.2.1 ∧
    t.heap.nodes.length = (w.heap.nodes.length + 1 + budget p.rows) + 1 + budget p'.rows

theorem together (a : Certificate left p) (b : Certificate right p')
    (live : ∃ w : World S, Ready r fn w) :
    ReadProgram.Total TemporalLex.lexAll DateSetter.parse (pair r right) left p
      (fun w : World S => Ready r fn w) (Both r fn p p') := by
  have full := (a S r fn live).transfer (b S r fn live) (fun _ _ _ _ post => post.1)
  refine full.restrict live (fun _ h => h) ?_
  rintro w y t _ ⟨eq,mid,⟨_,has,len,_⟩,ready,second,count,keepAll⟩
  obtain ⟨node,slot,ne⟩ := keepAll _ _ has.node
  exact ⟨eq,ready,⟨node,slot.trans has.slot,has.valid⟩,second,ne,by rw [count,len]⟩

def Shared (mode : Bool) (src : String) (strict : Bool) (other : String) :=
  ∃ h left p g right p', src = script mode (h ++ left) ∧ headerOK h = true ∧
    other = script strict (g ++ right) ∧ headerOK g = true ∧
    ∀ (S : Type) (r : Table) (fn : ObjectId), (∃ w : World S, Ready r fn w) →
      ReadProgram.Total TemporalLex.lexAll DateSetter.parse (pair r right) left p
        (fun w : World S => Ready r fn w) (Both r fn p p')

theorem share (first : Source mode src) (second : Source strict other) :
    Shared mode src strict other := by
  obtain ⟨h,left,p,same,ok,_,a⟩ := first
  obtain ⟨g,right,p',also,good,_,b⟩ := second
  exact ⟨h,left,p,g,right,p',same,ok,also,good,fun _ _ _ => together a b⟩

end JsProof.JSCert.Registered.DateWrite
