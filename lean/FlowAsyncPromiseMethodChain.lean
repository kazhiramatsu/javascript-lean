import FlowAsyncPromiseMethodCall

/-! Each link installs a fresh reaction. Native adoption allocates its
    own result capability after dispatching the cached then method. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseMethodComposition
open Async (Outcome)
open PromiseMethod (World Pair Link Job)
open Flow (Runs)

open PromiseMethod (Method Tag)

def register (source : Nat) (tag : Pair → Tag) : Small Unit :=
  .read fun s => .write s.allocate <|
    update fun t => t.listen source s.fresh.dest (tag s.fresh)

def connect (id : Nat) (link : Link) : Small Unit :=
  (update fun s => PromiseMethod.beforeThen s id).bind fun _ =>
    register id fun cap => .reaction cap link

def chain (id : Nat) : List Link → Small Nat
  | [] => .done id
  | link :: xs => .read fun s =>
    (connect id link).bind fun _ => chain s.fresh.dest xs

def native (target : Pair) : Async.Value → Small Unit
  | .promise id => register id (.forward target)
  | _ => .blocked "native then requires a promise"

def assimilate (dest : Nat) (v : Async.Value) (m : Method) : Small Unit :=
  .read fun s => .write (s.log (.dispatch dest v)) <|
    .read fun w => .write w.issue <|
      match m with
      | .custom body => calls (s.pair dest) (some v) body
      | .builtin => native (s.pair dest) v
      | .wrapper x =>
        (update fun t => t.append {} x).bind fun _ => native (s.pair dest) v

def forward (target ignored : Pair) (r : Outcome) : Small Unit :=
  (attempt target r).bind fun _ => attempt ignored Async.unitResult

theorem register_exact (s : World) (source : Nat) (tag : Pair → Tag) :
    Changes (register source tag) s (s.allocate.listen source s.fresh.dest (tag s.fresh)) :=
  Changes.read (Changes.write (Changes.update _))

theorem connect_exact (s : World) (id : Nat) (link : Link) :
    Changes (connect id link) s (PromiseMethod.connect s id link) := by
  unfold connect PromiseMethod.connect
  apply Changes.thenDo (Changes.update _)
  exact fun t => register_exact t _ _

theorem chain_exact (s : World) (id : Nat) (xs : List Link) :
    Gives (chain id xs) s (PromiseMethod.chain s id xs) := by
  induction xs generalizing s id with
  | nil => exact Gives.done
  | cons link xs ih =>
    rw [chain,PromiseMethod.chain]
    apply Gives.read
    apply Changes.yielding (connect_exact _ _ _)
    exact fun t => ih t _

theorem chain_append {a b : Nat} {xs ys : List Link} {s t : World} :
    Runs smallVM (chain a (xs ++ ys)) s b t ↔
      ∃ mid u, Runs smallVM (chain a xs) s mid u ∧ Runs smallVM (chain mid ys) u b t := by
  induction xs generalizing s a with
  | nil =>
    constructor
    · exact fun h => ⟨_,_,.done,h⟩
    · rintro ⟨_,_,r,rest⟩
      change Runs _ (.done a) _ _ _ at r
      cases r
      exact rest
  | cons x xs ih =>
    rw [List.cons_append,chain,Runs.read_iff,Runs.bind_iff]
    constructor
    · rintro ⟨_,u,h,more⟩
      obtain ⟨mid,v,part,last⟩ := ih.mp more
      exact ⟨mid,v,.read (Runs.bind_iff.mpr ⟨(),_,h,part⟩),last⟩
    · rintro ⟨mid,v,h,last⟩
      rw [chain,Runs.read_iff,Runs.bind_iff] at h
      obtain ⟨_,u,first,next⟩ := h
      exact ⟨(),u,first,ih.mpr ⟨mid,v,next,last⟩⟩

theorem native_exact (s : World) (target : Pair) (v : Async.Value) :
    Changes (native target v) s (PromiseMethod.native s target v) := by
  cases v <;> first | exact Changes.fail | exact register_exact _ _ _

theorem assimilate_exact (s : World) (dest : Nat) (v : Async.Value) (m : Method) :
    Changes (assimilate dest v m) s (PromiseMethod.assimilate s dest v m) := by
  apply Changes.read
  apply Changes.write
  apply Changes.read
  apply Changes.write
  cases m with
  | custom => exact calls_exact _ _ _ _
  | builtin => exact native_exact _ _ _
  | wrapper =>
    unfold PromiseMethod.assimilate
    apply Changes.thenDo (Changes.update _)
    exact fun _ => native_exact _ _ _

theorem forward_exact (s : World) (target ignored : Pair) (r : Outcome) :
    Changes (forward target ignored r) s (PromiseMethod.forward s target ignored r) := by
  unfold forward PromiseMethod.forward
  apply Changes.thenDo (attempt_exact _ _ _)
  exact fun _ => attempt_exact _ _ _

end JsProof.Test262.PromiseMethodComposition
