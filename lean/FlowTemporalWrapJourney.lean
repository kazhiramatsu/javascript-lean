import FlowTemporalWrapEnter
import FlowTemporalWrapTraverse

/-!
Run a block from its original outer scope. This computes every
slot from lexical declarations or actual reads, with the header
bindings restored for the next block.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWrapComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key ascii)
open TemporalMerge (Params Calendars At)
open TemporalMove (Context Store)
open TemporalDistance (Host Call)
open TopLevel (Env)
open TemporalDense
open Values (Text)
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j : ObjectId} {v z : DateValue} {d : Shift.Amount} {r : Host} {strict opt : Bool} {c : Context}
  {e f g : Env} {msg : Text} {target : Object}
open TemporalWrap (Block Assertion)
variable {xs ys : List Assertion} {q : Block} {qs rs : List Block}

open TemporalWrap (initial Outer labels)
open TemporalDay (Extension)
open TemporalMatrix (Ready)

def withinBlock (strict : Bool) (r : Host) (c : Context) (e : Env) (st : Store) (q : Block)
    (w : World S) (a : Calendars) :=
  if q.loop then visit strict r c e st q.assertions w a
  else invokeAll strict r c e st [] q.assertions w a

def executeBlock (strict opt : Bool) (r : Host) (c : Context) (e : Env) (q : Block)
    (w : World S) (a : Calendars) : Option (World S × Calendars) := do
  let st ← TemporalMove.run c (initial opt) q.locals
  let (f,u,l) ← scopeImage strict r c (initial opt) e w a q.locals
  withinBlock strict r c f st q u l

theorem within_exact {st : Store} (strict : Bool) (live : Ready r c.p w)
    (ready : TemporalMove.State r.prior c st e w a)
    (fresh : TemporalDay.found e TemporalWrap.unitKey = none) (ne : q.assertions.isEmpty = false)
    (uses : ∀ x ∈ q.assertions, x.unit.isNone = q.loop)
    (ok : ∀ label ∈ labels q.loop, TemporalWrap.tests c st q.assertions label) :
    ∃ t b, withinBlock strict r c e st q w a = some (t,b) ∧
      Pass (body strict r c e q) w a t b ∧ Extension w a t b := by
  cases loop : q.loop with
  | false =>
    have mem : [] ∈ labels q.loop := by rw [loop]; exact List.mem_cons_self
    obtain ⟨t,b,image,run,ex⟩ := invoke_exact strict (loop:=false) live.live ready
      (fun bad => (nomatch bad)) (ok [] mem)
    refine ⟨t,b,?_,before_iff.mpr ⟨ne,before_iff.mpr ⟨uses,?_⟩⟩,ex⟩
    · rw [withinBlock,loop]; exact image
    · rw [loop]; exact run
  | true =>
    rw [loop] at ok
    obtain ⟨t,b,image,run,ex⟩ := visit_exact strict live ready fresh
      (fun x hx => (uses x hx).trans loop) ok
    refine ⟨t,b,?_,before_iff.mpr ⟨ne,before_iff.mpr ⟨uses,?_⟩⟩,ex⟩
    · rw [withinBlock,loop]; exact image
    · rw [loop]; exact run

theorem block_exact (strict : Bool) (live : Ready r c.p w)
    (ready : TemporalMove.State r.prior c (initial opt) e w a)
    (root : Outer e) (ok : q.check c opt) :
    ∃ t b, executeBlock strict opt r c e q w a = some (t,b) ∧
      Pass (complete strict r c e q) w a t b ∧ Extension w a t b := by
  obtain ⟨fresh,ne,uses,st,work,tests⟩ := TemporalWrap.compiled ok
  obtain ⟨f,u,l,image,decl,ex,post,room⟩ := enter_exact strict ready root fresh work
  obtain ⟨t,b,result,ran,held⟩ := within_exact strict (live.keep ex.kept) post room ne uses tests
  exact ⟨t,b,Assign.bind_some_iff.mpr ⟨_,work,Assign.bind_some_iff.mpr ⟨_,image,result⟩⟩,
    choose_iff.mpr ⟨f,seq_iff.mpr ⟨u,l,decl,ran⟩⟩,ex.trans held⟩

def executeAll (strict opt : Bool) (r : Host) (c : Context) (e : Env) :
    List Block → World S → Calendars → Option (World S × Calendars)
  | [],w,a => some (w,a)
  | q::qs,w,a => do
    let (t,b) ← executeBlock strict opt r c e q w a
    executeAll strict opt r c e qs t b

theorem all_exact (strict : Bool) (live : Ready r c.p w)
    (ready : TemporalMove.State r.prior c (initial opt) e w a)
    (root : Outer e) (ok : qs.all (Block.check c opt)) :
    ∃ t b, executeAll strict opt r c e qs w a = some (t,b) ∧
      Pass (blocks strict r c e qs) w a t b ∧ Extension w a t b := by
  induction qs generalizing w a with
  | nil =>
    exact ⟨w,a,rfl,skip_iff.mpr ⟨rfl,rfl⟩,TemporalDay.same (World.unchanged _) _⟩
  | cons q qs ih =>
    obtain ⟨one,many⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨u,l,image,ran,keep⟩ := block_exact strict live ready root one
    obtain ⟨t,b,result,rest,ex⟩ := ih (live.keep keep.kept) (ready.extend keep) many
    exact ⟨t,b,Assign.bind_some_iff.mpr ⟨_,image,result⟩,seq_iff.mpr ⟨_,_,ran,rest⟩,keep.trans ex⟩

end JsProof.Test262.TemporalWrapComposition
