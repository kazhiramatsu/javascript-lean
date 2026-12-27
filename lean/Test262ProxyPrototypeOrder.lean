import Test262ProxyPrototypeStable

/-!
Explicit order laws for nested proxies. A mismatched prototype is checked
only after post-trap extensibility and prototype queries. Neither check is
performed on a false reply to [[SetPrototypeOf]].
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyPrototype
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
variable {next : Machine} {s t u r : World} {i : ObjectId}
  {q : Query} {m : Method} {args first second : List Event} {p : Option ObjectId}
  {proposal answer actual : V} {link : Link} {cb : Callback}

theorem proceed_normal {next : V → World → Option Action} {out}
    (rest : next answer s = some out) :
    proceed (.normal answer,args,s) next = some (prepend args out) :=
  repack rest rfl

theorem false_set (no : Properties.truthy answer = false) :
    validate next i (.set p) answer s = some (ok s (flag false)) := by
  rw [validate,no,ite_eq_right Bool.false_ne_true]

theorem false_prevent (no : Properties.truthy answer = false) :
    validate next i .prevent answer s = some (ok s (flag false)) := by
  rw [validate,no,ite_eq_right Bool.false_ne_true]

theorem extensible_target
    (status : next s i .extensible = some (.normal (flag true),first,t)) :
    prototypeCheck next s i m proposal answer =
      some (prepend first (ok t answer)) := by
  rw [prototypeCheck]
  refine repack status ?_
  apply proceed_normal
  rfl

theorem abrupt_status {err}
    (status : next s i .extensible = some (.abrupt err,first,t)) :
    prototypeCheck next s i m proposal answer = some (.abrupt err,first,t) := by
  rw [prototypeCheck]
  exact repack status rfl

theorem abrupt_get {err}
    (status : next s i .extensible = some (.normal (flag false),first,t))
    (read : next t i .get = some (.abrupt err,second,u)) :
    prototypeCheck next s i m proposal answer =
      some (prepend first (.abrupt err,second,u)) := by
  rw [prototypeCheck]
  refine repack status ?_
  apply proceed_normal
  dsimp only [asFlag,flag,Bind.bind,Option.bind]
  rw [read]; rfl

theorem matching_get
    (status : next s i .extensible = some (.normal (flag false),first,t))
    (read : next t i .get = some (.normal proposal,second,u)) :
    prototypeCheck next s i m proposal answer =
      some (prepend first (prepend second (ok u answer))) := by
  rw [prototypeCheck]
  refine repack status ?_
  apply proceed_normal
  dsimp only [asFlag,flag,Bind.bind,Option.bind]
  rw [read,ite_eq_right Bool.false_ne_true]
  dsimp only
  apply proceed_normal
  exact ite_eq_left rfl

theorem mismatch_get
    (status : next s i .extensible = some (.normal (flag false),first,t))
    (read : next t i .get = some (.normal actual,second,u))
    (ne : actual ≠ proposal) :
    prototypeCheck next s i m proposal answer =
      some (prepend first (prepend second (bad u (.inconsistent m)))) := by
  rw [prototypeCheck]
  refine repack status ?_
  apply proceed_normal
  dsimp only [asFlag,flag,Bind.bind,Option.bind]
  rw [read,ite_eq_right Bool.false_ne_true]
  dsimp only
  apply proceed_normal
  exact ite_eq_right ne

theorem set_stops
    (selected : select s i (.set p) = some (.invoke link cb))
    (trapped : call s i link (.set p) cb = some (.normal answer,args,t))
    (no : Properties.truthy answer = false) :
    layer next s i (.set p) = some (prepend args (ok t (flag false))) :=
  layer_iff.mpr (.returned selected trapped (false_set no))

theorem set_order
    (selected : select s i (.set p) = some (.invoke link cb))
    (trapped : call s i link (.set p) cb = some (.normal answer,args,t))
    (yes : Properties.truthy answer = true)
    (status : next t link.target .extensible = some (.normal (flag false),first,u))
    (read : next u link.target .get = some (.normal (fromProto p),second,r)) :
    layer next s i (.set p) = some
      (.normal (flag true),args ++ (first ++ (second ++ [])),r) := by
  apply layer_iff.mpr
  refine Layer.returned selected trapped
    (response := prepend first (prepend second (ok r (flag true)))) ?_
  rw [validate,yes,ite_eq_left rfl]
  exact matching_get status read

theorem set_mismatch
    (selected : select s i (.set p) = some (.invoke link cb))
    (trapped : call s i link (.set p) cb = some (.normal answer,args,t))
    (yes : Properties.truthy answer = true)
    (status : next t link.target .extensible = some (.normal (flag false),first,u))
    (read : next u link.target .get = some (.normal actual,second,r))
    (diff : actual ≠ fromProto p) :
    layer next s i (.set p) = some
      (.abrupt (.inconsistent .set),args ++ (first ++ (second ++ [])),r) := by
  apply layer_iff.mpr
  refine Layer.returned selected trapped
    (response := prepend first (prepend second (bad r (.inconsistent .set)))) ?_
  rw [validate,yes,ite_eq_left rfl]
  exact mismatch_get status read diff

theorem surface_difference :
    adapt true i .set (flag false) t = some (ok t (flag false)) ∧
    adapt false i .set (flag false) t = some (bad t (.returnedFalse .set)) :=
  ⟨rfl,rfl⟩
end JsProof.Test262.ProxyPrototype
