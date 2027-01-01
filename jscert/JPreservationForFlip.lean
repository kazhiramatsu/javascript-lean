import JPreservationForBinding

/-!
A guard is either initialized false, or initialized true and reset by
the update. Both paths end with false in the same cell. In particular,
the assertion about the final table is independent of the two reads.
-/
namespace JsProof.JSCert.Typed.Invariant.ForLoop
open Concrete Total Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

open Switch (Exact direct fields5 fields6)
variable {cfg : Input} {st next : St} {cx : Ctx} {o prior : Out}
variable {labs : Switch.Labels} {p : Stmt} {m : Switch.Saved}
variable {guard change : E (.opt .t_expr)} {r x v : T}

open Local (Cell table storeValue)
variable {key : E .t_string} {b strict free : Bool} {l d old : T} {xs : List T} {post : St}

structure Flip (cfg : Input) (st : St) (cx : Ctx) (key : E .t_string)
    (b : Bool) (next post : St) : Prop where
  setup : SetBit cfg st cx key b next
  reset : b = true → SetBit cfg next cx key false post
  skip : b = false → post = next

theorem Flip.frame (h : Flip cfg st cx key b next post) : Later st.val post.val := by
  cases b with
  | false => rw [h.skip rfl]; exact h.setup.assignment.frame
  | true => exact h.setup.assignment.frame.trans (h.reset rfl).assignment.frame

theorem Flip.final (h : Flip cfg st cx key b next post) : StateOK post.val := by
  cases b with
  | false => rw [h.skip rfl]; exact h.setup.assignment.final
  | true => exact (h.reset rfl).assignment.final

theorem flip_cell (bridge : Projects (Execution.Derives cfg))
    (cell : Cell st.val l d key.val free old) (context : Context st.val cx.val)
    (mode : cx.val.atN 3 = flag strict) (stack : (cx.val.atN 0).args = l :: xs)
    (b : Bool) :
    ∃ mid post : St, Flip cfg st cx key b mid post ∧
      post.val = storeValue st.val l d key.val free (flag false) ∧
      Cell post.val l (table d key.val free (flag false)) key.val free (flag false) := by
  obtain ⟨mid,set,changed,installed⟩ := set_cell (key := key) bridge cell context mode stack b
  cases b with
  | false => exact ⟨mid,mid,⟨set,(fun bad => nomatch bad),fun _ => rfl⟩,changed,installed⟩
  | true =>
    obtain ⟨last,reset,after,seen⟩ := set_cell (key := key) bridge installed
      (context.later set.assignment.frame) mode stack false
    have same : table (table d key.val free (flag true)) key.val free (flag false) =
        table d key.val free (flag false) := by rw [table,table,Catch.put_twice]; rfl
    rw [same] at seen
    rw [changed,Local.overwrite cell.state] at after
    exact ⟨mid,last,⟨set,fun _ => reset,(fun bad => nomatch bad)⟩,after,seen⟩

end JsProof.JSCert.Typed.Invariant.ForLoop
