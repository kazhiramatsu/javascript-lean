import JModelFiles
import FlowClassFreshFile
import FlowClassFactoryFile
import FlowClassStampFile
import FlowClassAbruptFile
import FlowClassYieldFile
import FlowTemporalMoveFile
import FlowTemporalYearFile
import FlowAsyncClassAllFile
import FlowAsyncPromiseIterFile
import FlowAsyncRejectFile
import FlowAsyncPromiseMethodFile
import FlowIntrinsicOwnFile
import FlowIntrinsicTemporalGetter
import FlowIntrinsicTypeFile

/-!
Source projections preserve the selected realm, compiler mode and job
trace. The fragment grammar of staged calendar scripts has its own reader.
Yielded keys require a lowering derivation before ordinary parsing.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem fresh_identities :
    Classes.Fresh.Pass mode src ↔
      Accepted sys s Classes.Fresh.lexAll Classes.Fresh.parse mode src
        (fun p => p.cmds.any Classes.Fresh.Cmd.assertion = true ∧ Classes.FreshFlow.Success p) := by
  rw [accepted_iff, ← Classes.FreshFlow.pass_iff]
  rfl

theorem factory_calls {realms} :
    Classes.Factory.Pass realms mode src ↔
      Accepted sys s Classes.Factory.lexAll Classes.Factory.parse mode src
        (fun p => p.valid = true ∧ p.realms = realms ∧ Classes.FactoryFlow.Success p) := by
  rw [accepted_iff, ← Classes.FactoryFlow.pass_iff]
  rfl

theorem stamp_proxy {logs} :
    Classes.Stamp.Pass logs mode src ↔
      Accepted sys s Classes.Stamp.lexAll Classes.Stamp.parse mode src
        (fun p => p.valid = true ∧ p.logs = logs ∧ Classes.StampFlow.Success p) := by
  rw [accepted_iff, ← Classes.StampFlow.pass_iff]
  rfl

theorem abrupt_key :
    Classes.KeyAbrupt.Pass mode src ↔
      Accepted sys s Classes.KeyAbrupt.lexAll Classes.KeyAbrupt.parse mode src
        Classes.KeyAbruptFlow.Success := by
  rw [accepted_iff, ← Classes.KeyAbruptFlow.pass_iff]
  rfl

theorem annual_cycle :
    TemporalYear.Pass mode src ↔
      Accepted sys s TemporalYear.lexAll TemporalYear.parse mode src
        (TemporalYearComposition.File mode) := by
  rw [accepted_iff, ← TemporalYearComposition.pass_iff]
  rfl

theorem async_class_all :
    AsyncClassAll.Pass mode src ↔
      Accepted sys s AsyncClassAll.lexAll AsyncClassAll.parse mode src
        (fun p => ∃ last, AsyncClassAllComposition.Success p last) := by
  rw [← AsyncClassAllComposition.pass_iff]
  exact execution

theorem promise_iterate :
    AsyncPromiseIter.Pass mode src ↔
      Accepted sys s AsyncPromiseIter.lexAll AsyncPromiseIter.parse mode src
        (fun p => ∃ last, AsyncPromiseIterComposition.Success p last) := by
  rw [← AsyncPromiseIterComposition.pass_iff]
  exact execution

theorem async_rejection :
    AsyncReject.Pass mode src ↔
      Accepted sys s AsyncReject.lexAll AsyncReject.parse mode src
        AsyncRejectComposition.Success := by
  rw [accepted_iff, ← AsyncRejectComposition.pass_iff]
  rfl

theorem promise_chain {helpers} :
    PromiseMethod.Pass helpers mode src ↔
      Accepted sys s PromiseMethod.lexAll PromiseMethod.parse mode src
        (fun p => PromiseMethodComposition.Success p helpers) := by
  rw [accepted_iff, ← PromiseMethodComposition.pass_iff]
  rfl

theorem intrinsic_own :
    IntrinsicOwn.Pass mode src ↔
      Accepted sys s IntrinsicOwn.lexAll IntrinsicOwn.parse mode src
        IntrinsicOwnComposition.File := by
  rw [accepted_iff, ← IntrinsicOwnComposition.pass_iff]
  rfl

theorem temporal_getter :
    TemporalGetter.Pass mode src ↔
      Accepted sys s TemporalGetter.lexAll TemporalGetter.parse mode src
        (TemporalGetterComposition.File mode) := by
  rw [accepted_iff, ← TemporalGetterComposition.pass_iff]
  rfl

theorem intrinsic_type :
    IntrinsicType.Pass mode src ↔
      Accepted sys s IntrinsicType.lexAll IntrinsicType.parse mode src
        IntrinsicTypeComposition.File := by
  rw [accepted_iff, ← IntrinsicTypeComposition.pass_iff]
  rfl

section
open Classes Classes.YieldKeys
open Classes.YieldKeys.Read

theorem one_piece {prior t ts p} (step : ReadOne prior t ts p) :
    piece prior t ts = some p ∧ p.rest.length ≤ ts.length := by
  cases step with
  | keep plain =>
    rw [piece.eq_def,ite_eq_right plain]
    exact ⟨rfl,Nat.le_refl _⟩
  | yielded word eq index =>
    cases eq
    rw [piece.eq_def,ite_eq_left word]
    dsimp only
    rw [index]
    exact ⟨rfl,Nat.le_succ _⟩

theorem lower_complete {prior ts tokens emitted} (chain : Lowered prior ts tokens emitted)
    {n : Nat} (enough : ts.length ≤ n) :
    lower prior n ts = some (tokens,emitted) := by
  induction chain generalizing n with
  | done => cases n <;> rfl
  | next first _ ih =>
    obtain ⟨eq,smaller⟩ := one_piece first
    cases n with
    | zero => cases enough
    | succ n =>
      rw [lower,eq]
      change (lower _ n _ >>= _) = _
      rw [ih (Nat.le_trans smaller (Nat.le_of_succ_le_succ enough))]
      rfl

theorem generator_read {ts : YieldKeys.Tokens} {p : YieldKeys.Program} :
    YieldKeys.parse ts = some p ↔
      ∃ inside tokens, Read.body ts = some inside ∧ Read.Lowered [] inside tokens p.yielded ∧
        WithComputed.parse tokens = some p.source := by
  constructor
  · exact YieldKeys.parsed
  · rintro ⟨inside,tokens,earlier,steps,parsed⟩
    rw [YieldKeys.parse,earlier]
    change (lower [] _ inside >>= _) = _
    rw [lower_complete steps (Nat.le_succ _)]
    change (WithComputed.parse tokens >>= _) = _
    rw [parsed]
    rfl

theorem yield_keys :
    YieldKeys.Pass mode src ↔
      Accepted sys s YieldKeys.lexAll YieldKeys.parse mode src YieldFlow.Success := by
  rw [accepted_iff,← YieldFlow.pass_iff]
  constructor
  · rintro ⟨ts,p,inside,tokens,lex,body,steps,parsed,ok⟩
    exact ⟨ts,p,lex,generator_read.mpr ⟨inside,tokens,body,steps,parsed⟩,ok⟩
  · rintro ⟨ts,p,lex,parse,ok⟩
    obtain ⟨inside,tokens,body,steps,parsed⟩ := generator_read.mp parse
    exact ⟨ts,p,inside,tokens,lex,body,steps,parsed,ok⟩

end

open Flow IteratorFragments

inductive Fragments where
  | atom (raw : String)
  | join (left right : Fragments)

def decodeChunks {A : Type} (read : String → Option A) (initial : Bool) :
    Fragments → Plan W Q R (List A × String)
  | .atom raw =>
    match read raw with
    | some stmt => .done ([stmt],IteratorFragments.start initial raw)
    | none => .blocked "invalid fragment"
  | .join left right =>
    (decodeChunks read initial left).bind fun first =>
    (decodeChunks read false right).bind fun second =>
    .done (first.1 ++ second.1,concat first.2 second.2)

variable {A : Type} {read : String → Option A} {initial : Bool}
  {raw : String} {xs : List A} {t : W} {tree : Fragments}

theorem decoded (ran : Runs sys (decodeChunks read initial tree) s (xs,raw) t) :
    Spells read initial xs raw ∧ t = s := by
  induction tree generalizing s t initial xs raw with
  | atom body =>
    rw [decodeChunks] at ran
    cases found : read body with
    | none => rw [found] at ran; cases ran
    | some stmt =>
      rw [found] at ran
      obtain ⟨eq,rfl⟩ := Runs.done_iff.mp ran
      cases eq
      exact ⟨.atom _ _ _ found,rfl⟩
  | join left right a b =>
    rw [decodeChunks,Runs.bind_iff] at ran
    obtain ⟨⟨ys,first⟩,u,one,rest⟩ := ran
    obtain ⟨⟨zs,last⟩,v,two,finish⟩ := Runs.bind_iff.mp rest
    obtain ⟨spec,rfl⟩ := a one
    obtain ⟨other,rfl⟩ := b two
    obtain ⟨eq,rfl⟩ := Runs.done_iff.mp finish
    cases eq
    exact ⟨.pair spec other,rfl⟩

theorem decoder_complete (grammar : Spells read initial xs raw) :
    ∃ tree, Runs sys (decodeChunks read initial tree) s (xs,raw) s := by
  induction grammar with
  | atom _ body _ parsed =>
    refine ⟨.atom body,?_⟩
    rw [decodeChunks,parsed]
    exact .done
  | pair _ _ left right =>
    obtain ⟨a,first⟩ := left
    obtain ⟨b,last⟩ := right
    refine ⟨.join a b,?_⟩
    rw [decodeChunks]
    exact first.bind (last.bind .done)

theorem fragments_iff :
    (∃ tree, Runs sys (decodeChunks read initial tree) s (xs,raw) s) ↔ Spells read initial xs raw :=
  ⟨fun ⟨_,run⟩ => (decoded run).1,decoder_complete⟩

theorem calendar_move :
    TemporalMove.Staged.Pass mode src ↔
      ∃ header body c tree, src = script mode (header ++ body) ∧ headerGrammar header = true ∧
        wp sys (decodeChunks (TemporalMove.read c) true tree)
          (fun result u => u = s ∧ result.2 = body ∧ TemporalMoveComposition.File mode c result.1) s := by
  rw [← TemporalMoveComposition.pass_iff]
  constructor
  · rintro ⟨header,body,c,items,bound,comment,grammar,assembled⟩
    obtain ⟨tree,ran⟩ := decoder_complete (sys := sys) (s := s) grammar
    exact ⟨header,body,c,tree,bound,(headerOK_eq header).symm.trans comment,
      (items,body),s,ran,rfl,rfl,assembled⟩
  · rintro ⟨header,body,c,tree,bound,comment,⟨items,produced⟩,u,ran,_,same,assembled⟩
    change produced = body at same
    subst body
    exact ⟨header,produced,c,items,bound,(headerOK_eq header).trans comment,(decoded ran).1,assembled⟩

end JsProof.JSCert.Registered.Files
