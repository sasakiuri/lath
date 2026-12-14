# Linux proof repair storage

This contract covers the explicitly requested [proof repair](repairs.md)
on Linux x86-64 GNU. It requires a local filesystem with stable device
and inode numbers, a mounted `/proc`, advisory `flock` on directories,
same-directory `renameat2(RENAME_EXCHANGE)` and working file and directory
`fsync`. There is no fallback to an overwriting rename. Network shares,
independent writable mounts of the same tree and filesystems without these
guarantees are outside the supported profile.

## Authorization and identity

The service captures the file before checking the proposed proof. It pins
the root, containing directory and original regular file with open descriptors.
Use the [project rules](project.md) for discovery, limits, locks and all
package inputs. Standalone manuscripts can be extensionless. Project repairs
target a root package `.lath` file. Reject symlinks in every component,
hard links, special files, set-ID and sticky bits, files without the owner
write bit and files with extended attributes, including POSIX ACLs. The
replacement must have the same owner, group and permission bits. Its inode
and timestamps can change.

Require the exact original SHA-256 revision, plus the complete snapshot in
project mode. Only the live service can issue a permit bound to that snapshot,
unit, original bytes, exact proposed text, checked trial and cancellation
state. A saved trial or caller-supplied verdict cannot authorize a write.
Check the same bounded module graph with the proposed unit substituted.
Derive the entire receipt from that same capture, including every input,
source revision, manifest and lock digest. A second acquisition could see
a transient replacement that has disappeared by the next check. The
revision map changes for one unit only. Keep the dependency lock intact.

## Cooperative protocol

1. After the trial, take nonblocking exclusive locks on the project root,
   each declared package directory and the containing directory. Acquire a
   common root and containing directory only once. A competing lock fails
   with `edit.conflict`. Cooperating writers of a standalone file lock its
   containing directory. Every project writer must also lock its project
   root for any change to inputs or membership.
2. Check the held directories and reopen the manuscript and project under
   the locks. Compare the original device, inode, change time, exact bytes
   and permissions. Check manifest discovery and the entire captured input
   inventory, including file identities, directory identities and contents.
   An identical-byte substitution is a conflict. The service rejects an
   unchanged proposal with `edit.unchanged` before publication. Even a
   redundant storage request leaves the existing inode in place.
3. Create an exclusive private `.lath-proof-<nonce>.tmp` sibling, write
   the full candidate, restore permission bits, sync and reread it. Recheck
   authorization and all inputs before exchanging the two names atomically.
4. Keep the displaced file under the temporary name. Confirm both held
   identities and exact contents, sync the directory and reopen the full
   published input set. Permit only the intended file change. Recompute
   the updated receipt, check live authorization and reopen all inputs
   again. Recheck authorization and compare both exchanged identities and
   change times against those recorded immediately after the exchange.
   Only then remove the displaced file. The final authorization is the
   cancellation cutoff for a successful operation. A later signal cannot
   retract a committed revision.

## Faults and recovery

A stale snapshot, changed identity or invalid authorization prevents
publication. An I/O failure reports `edit.write`. A failure after exchange
reverses the exchange and syncs the directory while both originals are
recoverable. Never overwrite an intervening replacement or discard edits
made through an open descriptor. If rollback cannot safely finish, return
`edit.recovery`, withhold success and inspect both names before retrying.
The diagnostic identifies the temporary name in the original containing
directory. A crash can leave a staged proposal or redundant backup. Readers
do not automatically restore or delete such files.

Linux offers no rename conditional on the target's expected inode. The
compare-and-swap guarantee covers cooperating writers while they hold the
directory locks. A reader bypassing those locks can observe the proposed
file before a rollback. Rechecks detect visible external changes but cannot
exclude arbitrary writes after the last comparison, a hostile directory
owner, abrupt power loss, uncatchable signals or persistent storage faults.
Always acquire a new snapshot for a new repair.
