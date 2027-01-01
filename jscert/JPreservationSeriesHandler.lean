import JPreservationSeriesAppend
import JPreservationSeriesExamples
import JPreservationCatchInitial
import JPreservationCanonical

/-!
Model try { throw literal; } catch (key) {} with both statement
blocks present. The carrier for names is JSCert's string domain.
These are AST theorems, with no parsing assumption about key spellings.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Series
open Concrete Total Total.Heap Window Control Sequence Global
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op


structure Handler where
  key : T
  token : T
  value : T
  name : Name key
  literal : Literal token value

def Handler.code (b : Handler) :=
  Catch.recover (block [raise b.token]) b.key (block []) absent

def Handler.write (b : Handler) (s : T) (n : Nat) := Catch.written s n b.key b.value

variable {cfg : Input} {st : St} {cx : Ctx} {n : Nat} {strict : Bool}
  {xs raw : List T}

theorem Handler.source (b : Handler) : Source .t_stat b.code :=
  Catch.recover_source (Sequence.block_source (.cons (raise_source b.literal) .nil))
    b.name (Sequence.block_source .nil) .none

theorem Handler.typed (b : Handler) : Has .t_stat b.code := by
  let stmt : Stmt := ⟨_,raise_typed b.literal⟩
  let items := F.sym47 stmt F.nil_0
  let body := F.stat_block_1 items
  let empty := F.stat_block_1 F.nil_0
  let key : E .t_string := ⟨b.key,b.name.typed⟩
  let whole := F.stat_try_3 body (F.Some_1 (F.sym42 key empty)) F.None_0
  have src := raise_source b.literal
  have one : items.val = ls [raise b.token] := singleton_list src.clean
  have left : body.val = block [raise b.token] := block_code one (.cons src .nil)
  have right : empty.val = block [] := block_code nil_list .nil
  have eq : whole.val = b.code := by
    change op {} "stat_try"
      [body.val,op {} "Some" [op {} "," [b.key,empty.val]],(@F.None_0 .t_stat).val] = _
    rw [left,right,Catch.none_eq]
    exact Catch.recover_code (Sequence.block_source (.cons src .nil))
      b.name (Sequence.block_source .nil) .none
  exact eq ▸ whole.property

theorem Handler.info (b : Handler) (strict : Bool) :
    annotate (flag strict) [] b.code = b.code ∧ collectVars b.code = [] := by
  have name := b.name
  obtain ⟨u,key,_⟩ := name
  obtain ⟨same,none⟩ := literal_info strict b.literal
  simp [code,Catch.recover,Catch.arm,present,pair,absent,atom,block,ls,raise,expr,key,units,
    annotate,collectVars,same,none]

theorem Alignment.handle (h : Alignment strict raw xs) (b : Handler) :
    Alignment strict (raw ++ [b.code]) (xs ++ [b.code]) :=
  h.push b.source b.typed (b.info strict).1 (b.info strict).2

theorem Handler.effect (b : Handler) (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK st.val) (hc : Context st.val cx.val) (alloc : Allocation st.val n) :
    Effect cfg st.val cx.val b.code (b.write st.val n) (result "normal") := by
  have h : Catch.Ready st.val cx.val b.key b.value n :=
    ⟨hs,hc,alloc,b.name,.primitive b.literal.value⟩
  let post : St := ⟨b.write st.val n,h.typed st.property cx.property⟩
  let scope : Ctx := ⟨Catch.caughtCtx cx.val n,h.has_context st.property cx.property⟩
  have first := literal_throw (st := st) (cx := cx) bridge b.literal hs hc
  have handler := Block.empty cfg post scope h.finish h.catch_ctx
  exact Catch.catch_only bridge (singleton_block first).effect alloc b.name h.value
    (Catch.all_canonical _) handler.effect

end JsProof.JSCert.Typed.Invariant.Script.Series
