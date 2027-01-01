import FlowLinearStore

/-! Pure writes and partial updates as primitive instructions. A successful
prefix supplies its entire updated store to the next instruction. A failed
prefix does not execute that instruction. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Flow.Linear

variable {S A : Type}

def modify (f : S → S) : Code S Unit := .read fun s => .write (f s) (.done ())

def update (f : S → Option S) : Code S Unit :=
  .read fun s => fetch (f s) fun t => .write t (.done ())

theorem modify_eq (f : S → S) (s : S) : store (modify f) s = some (f s) := rfl

theorem update_eq (f : S → Option S) (s : S) : store (update f) s = f s := by
  rw [update,store_read,store_fetch]
  cases f s <;> rfl

theorem store_test (ok : Bool) (next : Code S Unit) (s : S) :
    store (insist ok next) s = ((guard ok : Option Unit) >>= fun _ => store next s) := by
  cases ok <;> rfl

theorem store_prefix {x : Code S Unit} {s t : S} (ok : store x s = some t)
    (next : Code S Unit) : store (x.bind fun _ => next) s = store next t := by
  rw [store_then,ok]; rfl

theorem store_continue {x : Code S A} {s t : S} {a : A} (ok : effect x s = some (a,t))
    (next : A → Code S Unit) : store (x.bind next) s = store (next a) t := by
  rw [store_bind,ok]; rfl

theorem update_trace {f : S → Option S} {s t : S} :
    VM.Trace expansion (VM.start (update f) s) (VM.start (.done ()) t) ↔ f s = some t := by
  rw [store_trace,update_eq]

end JsProof.Flow.Linear
