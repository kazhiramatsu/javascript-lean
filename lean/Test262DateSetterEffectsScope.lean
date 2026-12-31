import Test262DateSetterEffectsLayout

/-! Materialize the complete argument list left to right before
starting its conversions. New closures preserve all earlier bindings. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.DateSetterEffects
open Objects Objects.Dates
open Values (Number)
open GeneratorMeta (key V)
open AnnexDate (table Ready)
open DateRealm (Holds)
set_option exponentiation.threshold 4096

inductive Installed : W → Scope → List Input → List V → W → Scope → Prop where
  | done : Installed w env [] [] w env
  | nanArg : Installed w env xs vs t out → Installed w env (.nan::xs) (nan::vs) t out
  | objectArg : Allocation w env x u tmp i → Installed u tmp xs vs t out →
      Installed w env (.object x::xs) (.object i::vs) t out

inductive Bound (w : W) (env : Scope) : List Input → List V → Prop where
  | done : Bound w env [] []
  | nanArg : Bound w env xs vs → Bound w env (.nan::xs) (nan::vs)
  | objectArg : Callback w env i x → Bound w env xs vs →
      Bound w env (.object x::xs) (.object i::vs)

variable {w u t : W} {env m out : Scope} {x : Assignment} {i : ObjectId}
  {xs : List Input} {vs : List V}

theorem Callback.keep (h : Callback w env i x) (ext : w.extendsHeap t)
    (pres : Preserves w env out) : Callback t out i x := by
  obtain ⟨f,obj,fn,proto,ne,body⟩ := h
  exact ⟨f,(ext.2 _ _ obj).1,(ext.2 _ _ fn).1,(ext.2 _ _ proto).1,ne,
    (pres _ _ fn).trans body⟩

theorem Bound.size (h : Bound w env xs vs) : vs.length = xs.length := by
  induction h with
  | done => rfl
  | nanArg _ ih | objectArg _ _ ih => rw [List.length_cons,List.length_cons,ih]

theorem Bound.replace (h : Bound w env xs vs) (r : Registers) : Bound (replace w r) env xs vs := by
  induction h with
  | done => exact .done
  | nanArg _ ih => exact .nanArg ih
  | objectArg a _ ih => exact .objectArg a ih

theorem install (w : W) (env : Scope) (xs : List Input) :
    ∃ vs t out, Installed w env xs vs t out ∧ w.extendsHeap t ∧
      Preserves w env out ∧ Bound t out xs vs := by
  induction xs generalizing w env with
  | nil =>
    exact ⟨[],w,env,.done,⟨rfl,fun _ _ h => ⟨h,rfl⟩⟩,fun _ _ _ => rfl,.done⟩
  | cons x xs ih =>
    cases x with
    | nan =>
      obtain ⟨vs,t,out,placed,ext,same,bound⟩ := ih w env
      exact ⟨_,t,out,.nanArg placed,ext,same,.nanArg bound⟩
    | object a =>
      obtain ⟨u,m,i,obj⟩ := allocate w env a
      obtain ⟨vs,t,out,placed,ext,same,bound⟩ := ih u m
      exact ⟨_,t,out,.objectArg obj placed,World.append obj.heap ext,
        fun j o h => (same j o (obj.heap.2 _ _ h).1).trans (obj.retains j o h),
        .objectArg (obj.callback.keep ext same) bound⟩

end JsProof.Test262.DateSetterEffects
