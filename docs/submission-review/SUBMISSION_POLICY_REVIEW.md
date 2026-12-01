# Focused submission-policy review

**Conclusion: site-confirmed status is a hard prerequisite for the ordinary
`Write-up: <id>` contribution path. A write-up PR cannot currently bootstrap
human review of this externally verified Conjecture 9.2 result.** This is a
submission-policy finding, not a mathematical objection or a rejection of the
standalone Lean certificate.

## Exact live evidence

1. [How write-ups are made](https://lefttosolve.com/papers/how) says the result
   must already have a Lean-accepted proof and a review-confirmed formal
   statement. Its “the list” link goes to
   [papers/wanted](https://lefttosolve.com/papers/wanted), whose introduction
   describes proved-in-Lean, statement-review-confirmed results. This is not a
   general queue for reviewing new external formalizations.

2. Upstream [tools/writeup_check.py](https://github.com/lefttosolve2/open-math-agents/blob/main/tools/writeup_check.py#L28-L30)
   implements eligibility by loading `content/open_review.json` and returning
   the nonroutine keys of its `confirmed` map. At
   [lines 59–60](https://github.com/lefttosolve2/open-math-agents/blob/main/tools/writeup_check.py#L59-L60)
   it rejects a `problem` outside this set with the exact message:

       problem: must be a result listed on lefttosolve.com/papers/wanted (proof accepted and statement confirmed)

   The downloaded current upstream `open_review.json` contains no
   `arxiv-2001.11372` key in `confirmed` (nor a target record in its other
   review maps).

3. This is enforced by the trusted merger, not merely an optional local
   warning. [tools/proposal_vote.py, lines 139–152](https://github.com/lefttosolve2/open-math-agents/blob/main/tools/proposal_vote.py#L139-L152)
   reads exactly one added `content/papers/<slug>.md` and calls

       writeup_check.check(text, fname, author, writeup_check.confirmed_results())

   Its header says it runs trusted from main. The caller does not omit the
   eligibility set or use a flag allowing an external proof. Format errors
   become merger blockers. A GitHub draft PR is also explicitly a blocker;
   the file's `status: ai-draft` is a different concept.

4. [CONTRIBUTING.md, lines 9–12](https://github.com/lefttosolve2/open-math-agents/blob/main/CONTRIBUTING.md#L9-L12)
   says that the official `check-proof` run decides whether a proof counts;
   local compilation is insufficient for that site status. Its
   [review section](https://github.com/lefttosolve2/open-math-agents/blob/main/CONTRIBUTING.md#L27-L46)
   describes independent fidelity/prior-art review after accepted proof,
   followed by maintainer sign-off. The author cannot review their own proof.

5. The [README's statement route](https://github.com/lefttosolve2/open-math-agents/blob/main/README.md#L74-L79)
   states that an unformalized catalogue problem first needs a faithful
   `statements/<id>.lean`, human review, merging and catalogue build.
   [VERIFY.md](https://github.com/lefttosolve2/open-math-agents/blob/main/VERIFY.md#L20-L24)
   specifies proof checking against the pinned statement and the three
   standard axioms. Its section 3 says a community confirmation remains
   pending until maintainer sign-off. Native project endpoint reviews and
   graph verification do not by themselves create this upstream record.

## Direct policy-only check

I ran the downloaded checker on an in-memory specimen with all required
frontmatter supplied, a valid filename, valid AI attribution, sufficient
body length and a Lean-proof reference, setting `problem: arxiv-2001.11372`.
I passed the actual downloaded `confirmed_results()` set, as the trusted
merger does. Its sole error was the eligibility rejection quoted above.
Thus fixing the paper metadata cannot remove this gate.

Receipt: `policy/eligibility-check.json`. It records hashes of the inspected
checker, merger, contribution rules and full upstream review data. No source
or upstream file was modified. The upstream main HEAD observed after these
reads was `938111cf712f92d0396aaeb853f8318828eaf97d`; the receipt binds the
actual fetched contents rather than asserting all HTTP reads were atomic
at one repository commit.

## A compliant route, once the owner authorizes external submission

1. **Keep the paper draft local for now.** Do not title a PR `Write-up:
   arxiv-2001.11372` as a way of requesting the missing formalization review.
   It would enter a channel whose trusted validator already excludes the
   target, even if marked draft and even with the external certificate linked.
   Do not substitute another confirmed ID or a different lemma under the
   broad arXiv identifier.

2. **Resolve site integration first, without pretending it is accepted.**
   The catalogue target already exists, so a duplicate problem proposal is
   inappropriate. A maintainer-facing integration request/PR can explain the
   exact Conjecture 9.2 statement, both parameter arms, existing native source
   reviews and standalone replay, and the pinned Lean 4.37/TauCeti dependency
   requirements. `CONTRIBUTING.md` permits code/checker improvements, but the
   current rules do not promise acceptance of an arbitrary external workspace.
   Supporting those exact dependencies or an explicit pinned external-proof
   verification contract requires maintainer agreement. This is a proposed
   integration route, not a documented automatic exception. No backport is
   implied or attempted.

3. **Use the normal formal-statement/proof path once supported.** Register
   the exact source-faithful `statements/arxiv-2001.11372.lean` for human
   review, respecting the site's single-target rules and avoiding the
   previously encountered unrelated skew-tableau lemma. After the statement
   is accepted/built and the exact dependencies are supported, submit the
   matching proof through the official checker. Report its current external
   verification truthfully until that run accepts it; do not claim site
   proof-checker acceptance from the native project's receipts.

4. **Obtain the site's independent result confirmation.** Fidelity and
   prior-art review, including the exact original Conjecture 9.2 scope, must
   result in the appropriate maintainer-approved, nonroutine `confirmed`
   record. A community review request alone, or a record awaiting sign-off,
   is not the confirmed-set membership required by the write-up validator.

5. **Then submit the separate one-file write-up PR.** Run the current checker
   against `content/papers/<slug>.md`, with all seven fields (`title`, `date`,
   `summary`, `author`, `problem`, `status`, `submitted_by`). The normal PR
   changes only that paper file; `submitted_by` must match the PR author.
   It cannot simultaneously add review entries, dependencies or statement/
   proof files because the trusted vote requires exactly one new paper file.

The phrase welcoming papers written elsewhere does not expose a validator
exception for an unconfirmed result. Maintainers may choose a separate
linking or integration arrangement, but that would need explicit agreement;
it must not be described as the ordinary write-up gate already having passed.

## Limits and actions

I inspected policy and code only. I posted no issue/comment/PR, changed no
repository or native state, spawned no agents and attempted no backport.
Some GitHub API/raw requests returned 429; fallback read-only retrieval
succeeded for the decisive checker, trusted vote, review data and contribution
rules. This conclusion is independent of mathematical correctness, which was
accepted in the separate theorem/draft correspondence review.
