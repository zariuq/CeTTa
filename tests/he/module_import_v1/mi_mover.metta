; A module that uses transform.
!(import! &self lib_transform)
(= (moved $space) (transform $space (job $j) (done $j)))
