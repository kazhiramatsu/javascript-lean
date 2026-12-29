import Test262StringRaw
import Test262TemplateValuesLiteral

/-! The raw and cooked arrays are frozen data objects. Tag calls in
this fragment have only primitive substitutions. Successful calls
preserve the full heap, including earlier template objects. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
namespace JsProof.Test262.StringRawTag
open Objects
open Values (Text)
open TemplateValues (Literal)
open Objects.StringRaw (Ops Prepared Appended Piece Substituted Advanced Visits Executes)

def inaccessible : Calls Unit := fun _ _ _ h => (.typeError,h)

def numeric : Objects.Value → Option ArraySearch.Offset
  | .primitive (.number n) => some (ArraySearch.truncate n)
  | _ => none

def ops : Ops Unit where
  base := ArraySearch.ordinary inaccessible (fun _ _ => none)
    (fun h v => (numeric v).map fun d => (.normal d,h))
  text h v := (StringScripts.codec.asText v).map fun c => (c,h)

variable {h t : Heap Unit}

theorem read_iff : ops.base.get h i k = some out ↔
    Get inaccessible h i k (.object i) h.nodes.length out := get_iff.symm

theorem read_frame (ok : ops.base.get h i k = some (.normal v,t)) : t = h := by
  obtain ⟨hit,_,rd⟩ := read_iff.mp ok
  generalize hit.map Found.descriptor = d at rd
  cases rd <;> rfl

theorem box_frame (ok : ArraySearch.toObject ops.base h v = some (.normal i,t)) :
    t = h := by
  cases v with
  | primitive v => cases v <;> cases ok
  | symbol => cases ok
  | object => cases ok; rfl

theorem measure_frame (ok : ArrayJoin.measure ops h i = some (.normal n,t)) :
    t = h := by
  obtain ⟨⟨c,a⟩,got,rest⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | typeError | throwValue => cases rest
  | normal v =>
    obtain ⟨⟨d,b⟩,cast,done⟩ := Assign.map_some rest
    change (numeric v).map (fun d => (.normal d,a) : _ → Outcome Unit ArraySearch.Offset) = _ at cast
    obtain ⟨_,_,off⟩ := Assign.map_some cast
    cases off
    cases done
    exact read_frame got

theorem prepare_frame (ok : Prepared ops h v (.normal p,t)) : t = h := by
  cases ok with
  | normal box a =>
    cases a with
    | normal got b =>
      cases b with
      | normal raw c =>
        cases c with
        | normal len eq =>
          cases eq
          exact (measure_frame len).trans ((box_frame raw).trans
            ((read_frame got).trans (box_frame box)))

theorem appended_frame (ok : Appended ops h v a (.normal b,t)) : t = h := by
  cases ok with
  | normal cast done =>
    obtain ⟨_,_,off⟩ := Assign.map_some cast
    cases off
    cases done.2
    rfl

theorem piece_frame (ok : Piece ops h source k a (.normal b,t)) : t = h := by
  cases ok with
  | normal got appended => exact (appended_frame appended).trans (read_frame got)

theorem substituted_frame (ok : Substituted ops h n args a (.normal b,t)) : t = h := by
  cases n with
  | zero => cases ok; rfl
  | succ => cases args with
    | nil => cases ok; rfl
    | cons => exact appended_frame ok

theorem advanced_frame (ok : Advanced ops h source k n args a (.normal b,t)) : t = h := by
  cases ok with
  | normal raw sub =>
    exact (substituted_frame sub).trans (piece_frame (Objects.StringRaw.piece_iff.mp raw))

theorem visited_frame (ok : Visits ops source h k args a n (.normal b,t) work) : t = h := by
  generalize eq : (Completion.normal b,t) = out at ok
  induction ok with
  | done => cases eq; rfl
  | typeError | thrown => cases eq
  | more first _ ih => exact (ih eq).trans (advanced_frame first)

theorem raw_frame (ok : Executes ops h template args (.normal s,t) work) : t = h := by
  obtain ⟨_,_,prepare,visits,_⟩ := ok.normal
  exact (visited_frame visits).trans (prepare_frame prepare)

end JsProof.Test262.StringRawTag
