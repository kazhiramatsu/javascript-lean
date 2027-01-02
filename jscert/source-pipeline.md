# Compare chains of strict calls

[Pipeline.compare](JSourcePipelineCheck.lean) accepts two lists of
sources in the language of [one-parameter functions](source-mutable.md).
It returns no verdict if either list is unsupported. Otherwise it
decides whether the two chains give the same answer for every admissible
input. The [witness theorem](JSourcePipelineWitness.lean) provides a
distinguishing input when they differ. A probe of `undefined` or
`true` suffices for this particular grammar because the
[normal form proof](JSourcePipelineForm.lean) gives exactly four possible
behaviors. The chain can return the input, replace truthy inputs with
`false` while preserving falsy values, always return `true`, or always
return `false`. The two probes distinguish all four.

The [execution](source-pipe.md) creates the functions and passes each
result to the next call. [The context theorem](JSourcePipelineContext.lean)
allows the same accepted prefix and suffix around two equivalent
chains. The [machine theorem](JSourcePipelineMachine.lean) uses a common,
sufficiently large execution budget and ordinary Flow results.

A [client](JSourcePipelineClient.lean) may reuse a chain and choose its
next request using a previous reply. The [adaptive theorem](JSourcePipelineAdaptive.lean)
equates the comparison result with agreement for every such well-founded
client, including the entire history. Examples include forwarding the
same object twice and stopping after different numbers of rounds.

The [observation boundary](JSourcePipelineBoundary.lean) keeps the original
objects and environments visible. Newly allocated internal records are
outside this comparison. Different chain lengths can leave different
allocation cursors even if every reply is identical. In particular,
returning the input object and returning it through an identity function
produce the same visible reference and preserve its contents.

[The audit](JSourcePipelineAudit.lean) covers 88 declarations in 16 modules.
