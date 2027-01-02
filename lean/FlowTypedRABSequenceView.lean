import FlowTypedRABSequenceMutate
import FlowLinearPaired

/-! The engine provides a VM query and its byte-level obligations.
A query runs against the current logical view in a local scope. Only
the explicit resize and fill instructions can alter the shared buffer. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeSequence
open Flow.Linear (Code machine effect ask require isolate)
open Flow (Runs)
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open IteratorResize (Buffer Region Image owner extent span)
open IteratorStable (Engine Action Mutation Rule setCell Steps)
open TypedResizeComposition (snapshot snapshot_iff)
open DataViewFlow (Trace)
variable {A D : Type} {e : Element} {le : Bool} {s t : Buffer} {b d : Block}
  {i n x : Nat} {rule : Rule} {m : Mutation} {eng : Engine A}
  {q : A} {xs ys : List (Action A)}

structure Lens {A : Type} (eng : Engine A) where
  inspect : Element → Bool → Buffer → Block → A → Prop
  code : Element → Buffer → A → Code Unit Unit
  realizes : ∀ {e le s b q}, inspect e le s b q ↔ eng.real e le s b q
  runs : ∀ {e le s b q}, Image e le s b → inspect e le s b q → Trace (code e s q) () () ()

variable {l : Lens eng} {a : Action A}

def step (l : Lens eng) (e : Element) : Action A → Code Buffer Unit
  | .mutate m => mutate m
  | .observe q => .read fun s => ask (l.code e s q) .done

def Edge (l : Lens eng) (e : Element) (le : Bool) (s : Buffer) (b : Block) :
    Action A → Buffer → Block → Prop
  | .mutate m,t,d => ResizeAccess.Changed e le s b m d ∧ t = m.apply s ∧
      Trace (snapshot e le t d) () () ()
  | .observe q,t,d => l.inspect e le s b q ∧ t = s ∧ d = b

theorem stepped (image : Image e le s b) (ran : Edge l e le s b a t d) :
    Runs machine (step l e a) s () t := by
  cases a with
  | mutate =>
    obtain ⟨changed,rfl,_⟩ := ran
    exact mutates image changed
  | observe =>
    obtain ⟨inspected,rfl,_⟩ := ran
    exact .read (Flow.Linear.ask_iff.mpr ⟨(),l.runs image inspected,.done⟩)

def program (l : Lens eng) (e : Element) (le : Bool) :
    Flow.Linear.Paired.Program Buffer Block (Action A) where
  valid s b := Trace (snapshot e le s b) () () ()
  step := Edge l e le
  code := step l e
  projects image ran := stepped (snapshot_iff.mp image) ran

def Route (l : Lens eng) (e : Element) (le : Bool) :=
  Flow.Linear.Paired.Path (program l e le)

theorem route_iff (image : Image e le s b) :
    Route l e le s b xs t d ↔ Steps eng e le s b xs t d := by
  induction xs generalizing s b with
  | nil =>
    constructor
    · rintro ⟨_,rfl,rfl⟩; exact .done
    · intro done; cases done; exact ⟨snapshot_iff.mpr image,rfl,rfl⟩
  | cons a xs ih =>
    constructor
    · rintro ⟨_,u,middle,first,more⟩
      cases a with
      | mutate =>
        obtain ⟨changed,rfl,seen⟩ := first
        have valid := snapshot_iff.mp seen
        exact .write (ResizeAccess.changed_iff.mp changed) valid ((ih valid).mp more)
      | observe =>
        obtain ⟨inspected,rfl,rfl⟩ := first
        exact .observe (l.realizes.mp inspected) ((ih image).mp more)
    · intro ok
      cases ok with
      | write changed seen more =>
        exact ⟨snapshot_iff.mpr image,_,_,⟨ResizeAccess.changed_iff.mpr changed,rfl,
          snapshot_iff.mpr seen⟩,(ih seen).mpr more⟩
      | observe old more =>
        exact ⟨snapshot_iff.mpr image,_,_,⟨l.realizes.mpr old,rfl,rfl⟩,(ih image).mpr more⟩

theorem append :
    Route l e le s b (xs ++ ys) t d ↔
      ∃ mid a, Route l e le s b xs mid a ∧ Route l e le mid a ys t d :=
  Flow.Linear.Paired.append

end JsProof.Test262.ResizeSequence
